(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement (patch 0009) for Lean's
   _private.Lean.Compiler.NameMangling.0.String.digitChar._proof_1:
   n < 16 and n < 10 give UInt32.isValidChar (n + 48)
   (the character of a hexadecimal digit n is valid).  The import times out on
   Lean's proof (literals of 5000 or more, written as chains of doublings).  This proof reads n < 16 as a bound of n.toNat
   (RootU32.v), unfolds (n + 48).toNat to (n.toNat + 48) % 2 ^ 32
   (UInt32.add, BitVec.add; [toNat_add] below, which names instAddUInt32 and so
   cannot go in RootU32.v) and proves the first disjunct,
   (n.toNat + 48) % 2 ^ 32 < 55296, with lia (RootNat.v). *)
Module DigitCharProof1M.
Import RootNat.
Lemma toNat_add (a b : UInt32) :
  UInt32_toNat (HAdd_hAdd_inst7 UInt32 UInt32 UInt32 (instHAdd_inst1 UInt32 instAddUInt32) a b)
  = nMod (nAdd (UInt32_toNat a) (UInt32_toNat b)) RootU32.two32.
Proof. reflexivity. Qed.
End DigitCharProof1M.
Definition DigitCharProof1_checked :
  forall (v_n : UInt32), @LT_lt_inst1 UInt32 instLTUInt32 v_n (@OfNat_ofNat_inst1 UInt32 16 (@UInt32_instOfNat 16)) -> @LT_lt_inst1 UInt32 instLTUInt32 v_n (@OfNat_ofNat_inst1 UInt32 10 (@UInt32_instOfNat 10)) -> @UInt32_isValidChar (@HAdd_hAdd_inst7 UInt32 UInt32 UInt32 (@instHAdd_inst1 UInt32 instAddUInt32) v_n (@OfNat_ofNat_inst1 UInt32 48 (@UInt32_instOfNat 48))).
Proof.
  intros n H16 _.
  apply RootU32.lt_of in H16; [ | RootU32.lit_bound ].
  cbn [nat_of_Nat] in H16.
  apply Or_inl.
  rewrite DigitCharProof1M.toNat_add, (RootU32.lit 48) by RootU32.lit_bound.
  apply RootNat.lt_mod_small; RootU32.lit_bound.
Qed.
Register DigitCharProof1_checked as lean._private_Lean_Compiler_NameMangling0_String_digitChar__proof_1.checked.
