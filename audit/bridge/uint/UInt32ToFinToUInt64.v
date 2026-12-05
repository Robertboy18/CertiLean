(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement for Lean's UInt32.toFin_toUInt64._proof_1 (Init/Data/UInt/Lemmas.lean), the bound
   UInt32.size <= UInt64.size of UInt32.toFin_toUInt64, which Lean proves by decide (Nat.decLe on the two literals):
   the import of its closure stops on it with "Timed out (Lean
   Line Timeout)".  This proof compares 32 with 64 doublings of 1 (UIntBounds.le_iterD_add; UIntBounds.v, which
   run.sh loads first) as powers of 2 (pow2_iterD), then turns both powers into the doubling chains of the two
   literals (pow2_succ'), so the final exact compares syntactically equal chains.  Giving le_iterD_add's statement
   directly for the goal overflows the stack in the unifier ("Stack overflow."); this form checks
   at once and is closed under the global context. *)
Definition UInt32_toFin_toUInt64__proof_1_checked : LE_le_inst1 Nat instLENat UInt32_size UInt64_size.
Proof.
  assert (h : Nat_le (Nat_pow 2 (UIntBounds.Nat_of_nat' 32)) (Nat_pow 2 (UIntBounds.Nat_of_nat' 64))).
  { rewrite (UIntBounds.pow2_iterD 32), (UIntBounds.pow2_iterD 64).
    exact (UIntBounds.le_iterD_add (Nat_succ Nat_zero) 32 32). }
  cbn [UIntBounds.Nat_of_nat'] in h.
  rewrite !UIntBounds.pow2_succ' in h.
  exact h.
Qed.
Register UInt32_toFin_toUInt64__proof_1_checked as lean.UInt32_toFin_toUInt64__proof_1.checked.
