(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* The checked replacement (patch 0009) for Lean's
   LeanCodegen.EmitC.ToClight.addDeclaredLocal_preservesLocal. Its Lean proof
   applies addDeclaredLocal_preserves_local, which is stated at the result
   [()], to a hypothesis about an arbitrary [result : Unit]; Lean's kernel
   identifies [result] with [()] by eta for unit-like structures, Rocq has no
   such rule (a record without fields is not primitive, so it has no eta).
   This proof destructs [result] first and then applies the same lemma. The
   type is the exported one; the theorem is in SProp, so the plugin's check
   that the exported body is convertible holds by proof irrelevance. *)
Definition LeanCodegen_EmitC_ToClight_addDeclaredLocal_preservesLocal_checked
  (binding : LeanCodegen_EmitC_ToClight_LocalBinding) :
  LeanCodegen_EmitC_ToClight_PreservesLocal Unit
    (LeanCodegen_EmitC_ToClight_addDeclaredLocal binding).
Proof.
  intros initialState result finalState name existing.
  destruct result.
  exact (LeanCodegen_EmitC_ToClight_addDeclaredLocal_preserves_local binding existing name
    initialState finalState).
Defined.
Register LeanCodegen_EmitC_ToClight_addDeclaredLocal_preservesLocal_checked as
  lean.LeanCodegen_EmitC_ToClight_addDeclaredLocal_preservesLocal.checked.
