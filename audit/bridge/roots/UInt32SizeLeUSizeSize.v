(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement of Lean's UInt32.size_le_usizeSize (Init/Data/UInt/Lemmas.lean:358, Lean 4.35):
   UInt32.size <= USize.size, on both platforms.  A theorem of check_sound's closure
   whose import stops with "Stack overflow.": its Lean proof (cases USize.size_eq <;>
   simp_all +decide) decides 4294967296 <= 4294967296 and 4294967296 <= 18446744073709551616 in the kernel's unary
   arithmetic.  This proof takes USize.size_eq's two cases (imported as USize_size_eq_checked, USizeSizeEq.v), moves
   USize.size to each literal by a match (no rewrite with a closed equation) and proves both bounds in nat
   (RootNat.to_le, RootNat.norm, lia, as UInt8SizeLtUSizeSize.v).  No power is computed.  No premise is added. *)
From Stdlib Require Import Arith Lia.
Module UInt32SizeLeUSizeSizeM.
(* UInt32.size <= L from USize.size = L, for a variable L *)
Lemma le_at (L : Nat) (e : @LeanImport.Lean.eq Nat USize_size L) (h : @LE_le_inst1 Nat instLENat UInt32_size L) :
  @LE_le_inst1 Nat instLENat UInt32_size USize_size.
Proof.
  exact (match Eq_symm _ _ _ e in LeanImport.Lean.eq _ y return @LE_le_inst1 Nat instLENat UInt32_size y with
         | LeanImport.Lean.eq_refl _ => h end).
Qed.
Definition UInt32SizeLeUSizeSize_checked : (@LE_le_inst1 Nat instLENat UInt32_size USize_size).
Proof.
  destruct USize_size_eq_checked as [e|e]; apply (le_at _ e); cbn [UIntBounds.iterD];
    match goal with |- LE_le_inst1 _ _ _ ?b => apply (RootNat.to_le UInt32_size b) end;
    cbv [UInt32_size]; RootNat.norm; lia.
Qed.
End UInt32SizeLeUSizeSizeM.
Register UInt32SizeLeUSizeSizeM.UInt32SizeLeUSizeSize_checked as lean.UInt32_size_le_usizeSize.checked.
