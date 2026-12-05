(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement (patch 0009) for Lean's Char.utf8Size_eq_two_iff
   (Init/Data/String/Decode.lean): c.utf8Size = 2 <-> 127 < c.val /\ c.val <= 0x7ff, for every c : Char.
   The import does not finish Lean's proof (fun_cases and simp_all on UInt32
   bounds) within its Line Timeout of 30 s (in the closure of
   EndToEnd.EmptyByte.execution).  This proof splits the three decisions of
   Char.utf8Size and reads them and the bounds of the statement as nat bounds
   (RootUtf8.v and RootNat.v, loaded before the first replacement). *)
Definition Utf8SizeEqTwoIff_checked : forall c : Char,
  Iff (LeanImport.Lean.eq (Char_utf8Size c) (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)))
    (And (LT_lt_inst1 UInt32 instLTUInt32 (OfNat_ofNat_inst1 UInt32 127 (UInt32_instOfNat 127)) (Char_val c)) (LE_le_inst1 UInt32 instLEUInt32 (Char_val c) (OfNat_ofNat_inst1 UInt32 2047 (UInt32_instOfNat 2047)))).
Proof. RootUtf8.solve_iff. Qed.
Register Utf8SizeEqTwoIff_checked as lean.Char_utf8Size_eq_two_iff.checked.
