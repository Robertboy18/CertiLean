(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* Four checked replacements of PowBounds.v under the numbers that Lean now gives their theorems: Lean's
     _private.LeanCodegen.Simulation.Concrete.Laws.0.LeanCodegen.CompCert.V318.Concrete.Laws.CaseOperators.equal_uint32_int._proof_1_14,
     _private.LeanCodegen.Simulation.Concrete.Laws.0.LeanCodegen.CompCert.V318.Concrete.Laws.CaseOperators.equal_uint32_long._proof_1_5,
     LeanCodegen.CompCert.V318.Concrete.Laws.CaseOperators.laws._proof_1_5 and
     LeanCodegen.CompCert.V318.Concrete.Laws.CaseOperators.laws._proof_1_6
   (each type is the one of the old number with its binder names and
   infos erased) are the omega side
   conditions that PowBounds.v replaces as equal_uint32_int._proof_1_167,
   equal_uint32_long._proof_1_168, laws._proof_1_168 and laws._proof_1_169, names that no export
   declares.  Each new type is the old one but for the names and kinds of its
   binders, which the import's check of a
   replacement (patch 0009: the type of the registered constant convertible with the translated type) does not
   depend on.  Without these four, roots_pairs skips the old names (not declared) and the import checks Lean's
   proof of the first and stops on the 120 s Line Timeout.

   The file registers PowBounds.v's four definitions, unchanged, for the new names, one constant for two names as
   TargetValidLp64.v does, so that PowBounds.v stays unchanged.  It
   is loaded once ("@alone" group $powrenum of lists.sh roots_pairs, after RootNat.v and PowBounds.v) before the
   first of the four.  No definition, no premise. *)
Register EqualUint32IntProof1167_checked as lean._private_LeanCodegen_Simulation_Concrete_Laws0_LeanCodegen_CompCert_V318_Concrete_Laws_CaseOperators_equal_uint32_int__proof_1_14.checked.
Register EqualUint32LongProof1168_checked as lean._private_LeanCodegen_Simulation_Concrete_Laws0_LeanCodegen_CompCert_V318_Concrete_Laws_CaseOperators_equal_uint32_long__proof_1_5.checked.
Register LawsProof1168_checked as lean.LeanCodegen_CompCert_V318_Concrete_Laws_CaseOperators_laws__proof_1_5.checked.
Register LawsProof1169_checked as lean.LeanCodegen_CompCert_V318_Concrete_Laws_CaseOperators_laws__proof_1_6.checked.
