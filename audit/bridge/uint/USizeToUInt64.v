(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement for Lean's USize.toUInt64._proof_1, the bound
   a.toBitVec.toNat < UInt64.size of USize.toUInt64.  Lean's proof is
   [Nat.lt_of_lt_of_le (BitVec.isLt a.toBitVec) USize.size_le]: it uses
   [USize.size_le : USize.size <= 2 ^ 64] at the type
   [USize.size <= UInt64.size], and the import converts 2 ^ 64 with
   18446744073709551616 through the unary Nat.pow (it times out at 30 s).
   This proof takes the same two bounds and rewrites 2 ^ 64 to 64 doublings
   of 1 (UIntBounds.v and USizeSizeLe.v, which run.sh loads first), which the
   kernel compares with the literal's chain of doublings. *)
Lemma USize_toUInt64_bound (v : Nat) (h : Nat_le (Nat_succ v) USize_size) :
  Nat_le (Nat_succ v) UInt64_size.
Proof.
  pose proof USize_size_le_checked as le.
  change (Nat_le USize_size (Nat_pow 2 64)) in le.
  rewrite !UIntBounds.pow2_succ' in le.
  exact (UIntBounds.le_trans' _ _ _ h le).
Qed.
Definition USize_toUInt64__proof_1_checked (a : USize) :
  LT_lt_inst1 Nat instLTNat (BitVec_toNat System_Platform_numBits (USize_toBitVec a)) UInt64_size :=
  USize_toUInt64_bound _ (LeanImport.Lean.isLt _ (BitVec_toFin _ (USize_toBitVec a))).
Register USize_toUInt64__proof_1_checked as lean.USize_toUInt64__proof_1.checked.
