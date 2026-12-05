(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(* Checked replacements (patch 0009): a constant registered as
   [lean.<name>.checked] replaces the exported definition <name> only if the
   exported type and body are convertible to the constant's type and value.
   This file tests the check on Clight.noAttr of the step export (line
   @NOATTR_LINE@, filled in by run.sh): a replacement with the wrong type and
   one with the wrong body are rejected, one with the exported value is
   accepted, and the part of the export after it and before Char.ofNatAux
   (line @CHAR_LINE@) is then checked against it.  This import is a test of
   the mechanism only; no lemma uses it (the lemmas are stated over
   ImportStep.v).  ImportStep.v and ImportValues.v use the mechanism for
   Char.ofNatAux (CharOfNatAux.v). *)
From LeanImport Require Import Lean.
Set Lean Error Mode "Fail".
Lean Import "out/step.ndjson" 1 @NOATTR_LINE@.

Local Abbreviation Attr := LeanCodegen_CompCert_V318_Clight_Attr.
Local Abbreviation Attr_mk := LeanCodegen_CompCert_V318_Clight_Attr_mk.

Definition noAttr_wrong_type : Bool := Bool_false.
Register noAttr_wrong_type as lean.LeanCodegen_CompCert_V318_Clight_noAttr.checked.
Fail Lean Import "out/step.ndjson" @NOATTR_LINE@ @NOATTR_END@.

Definition noAttr_wrong_body : Attr := Attr_mk Bool_true (Option_none_inst1 Nat).
Register noAttr_wrong_body as lean.LeanCodegen_CompCert_V318_Clight_noAttr.checked.
Fail Lean Import "out/step.ndjson" @NOATTR_LINE@ @NOATTR_END@.

Definition noAttr_checked : Attr := Attr_mk Bool_false (Option_none_inst1 Nat).
Register noAttr_checked as lean.LeanCodegen_CompCert_V318_Clight_noAttr.checked.
Lean Import "out/step.ndjson" @NOATTR_LINE@ @CHAR_LINE@.
Print LeanCodegen_CompCert_V318_Concrete_removeAttributes.
