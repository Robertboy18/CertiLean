(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement (patch 0009) for Lean's Char.utf8Size_eq_four_iff
   (Init/Data/String/Decode.lean): c.utf8Size = 4 <-> 0xffff < c.val, for every c : Char.
   The import does not finish Lean's proof (fun_cases and simp_all on UInt32
   bounds) within its Line Timeout of 30 s (in the closure of
   EndToEnd.EmptyByte.execution).  This proof splits the three decisions of
   Char.utf8Size and reads them and the bounds of the statement as nat bounds
   (RootUtf8.v and RootNat.v, loaded before the first replacement). *)
Definition Utf8SizeEqFourIff_checked : forall c : Char,
  Iff (LeanImport.Lean.eq (Char_utf8Size c) (OfNat_ofNat_inst1 Nat 4 (instOfNatNat 4)))
    (LT_lt_inst1 UInt32 instLTUInt32 (OfNat_ofNat_inst1 UInt32 RootUtf8.L65535 (UInt32_instOfNat RootUtf8.L65535)) (Char_val c)).
Proof. RootUtf8.solve_iff. Qed.
Register Utf8SizeEqFourIff_checked as lean.Char_utf8Size_eq_four_iff.checked.
