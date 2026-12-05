(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* A checked replacement for [LeanCodegen.RuntimeLimits.lean64._proof_1]
   (patch 0009), loaded by ImportStep.v before that entry of the export.

   [RuntimeLimits.lean64] (LeanCodegen/Impure/Ready.lean) takes the default
   proof [by omega] of the field [maxClosureArguments_le :
   maxClosureArguments <= 2 ^ 31] at the default [maxClosureArguments =
   2 ^ 31].  Its proof [_proof_1 : Not (2 ^ 31 <= 2 ^ 31) -> False] is a
   [Lean.Omega] certificate over the integer [2 ^ 31], which Rocq's kernel
   with unary numerals does not check within the 30 s bound of the import
   (Lean Line Timeout).  The entry is in the export through the contract
   layer of the runtime: [Contract.NatComparison.Rule] reads natural
   numbers with [MpzGhost.natOf], which compares with
   [Source.Model.bound = smallNatBound RuntimeLimits.lean64].

   [lean64_proof_1_checked] has the same type.  Its proof applies the
   hypothesis to [Nat_le_refl (2 ^ 31)], without computing [2 ^ 31].  The
   type is an SProp, so the plugin checks only that the types are
   convertible. *)

Local Abbreviation pow31 :=
  (HPow_hPow_inst7 Nat Nat Nat (instHPow_inst3 Nat Nat (instPowNat_inst1 Nat instNatPowNat))
     (OfNat_ofNat_inst1 Nat 2 (instOfNatNat 2)) (OfNat_ofNat_inst1 Nat 31 (instOfNatNat 31))).

Definition lean64_proof_1_checked : Not (LE_le_inst1 Nat instLENat pow31 pow31) -> False :=
  fun h => h (Nat_le_refl pow31).
Register lean64_proof_1_checked as lean.LeanCodegen_RuntimeLimits_lean64__proof_1.checked.
