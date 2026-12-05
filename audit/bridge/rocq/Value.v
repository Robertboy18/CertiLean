(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** Correspondence between CompCert 3.18's values ([Values.val]) and the
    imported Lean model [LeanCodegen.CompCert.V318.Concrete.Value] (the
    overview is in README.md, "What it checks").

    The Lean values carry bit patterns: integers correspond through their
    unsigned value and floats through their bits, as in [rocq/Expr.v].  A
    pointer is a block, a [positive] on both sides, and an offset: Lean's
    [Offset] is [UInt64], CompCert's [ptrofs] on x86_64 ([Archi.ptr64 = true])
    corresponds to [int64] through [Ptrofs.to_int64]. *)
From Stdlib Require Import ZArith.
From compcert Require Import Coqlib Integers Floats Values.
From LeanImport Require Lean.
Require Bridge.ImportStep.
Require Import Bridge.Types Bridge.Expr.

Local Abbreviation LValue := Bridge.ImportStep.LeanCodegen_CompCert_V318_Concrete_Value.

Definition val_to_lean (v : val) : LValue :=
  match v with
  | Vundef => Bridge.ImportStep.LeanCodegen_CompCert_V318_Concrete_Value_undefined
  | Vint i => Bridge.ImportStep.LeanCodegen_CompCert_V318_Concrete_Value_int (uint32_to_lean i)
  | Vlong i => Bridge.ImportStep.LeanCodegen_CompCert_V318_Concrete_Value_long (uint64_to_lean i)
  | Vfloat f =>
      Bridge.ImportStep.LeanCodegen_CompCert_V318_Concrete_Value_float (uint64_to_lean (Float.to_bits f))
  | Vsingle f =>
      Bridge.ImportStep.LeanCodegen_CompCert_V318_Concrete_Value_single
        (uint32_to_lean (Float32.to_bits f))
  | Vptr b o =>
      Bridge.ImportStep.LeanCodegen_CompCert_V318_Concrete_Value_pointer (positive_to_lean b)
        (uint64_to_lean (Ptrofs.to_int64 o))
  end.

Definition val_of_lean (v : LValue) : val :=
  match v with
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Concrete_Value_undefined => Vundef
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Concrete_Value_int i => Vint (uint32_of_lean i)
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Concrete_Value_long i => Vlong (uint64_of_lean i)
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Concrete_Value_float b =>
      Vfloat (Float.of_bits (uint64_of_lean b))
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Concrete_Value_single b =>
      Vsingle (Float32.of_bits (uint32_of_lean b))
  | Bridge.ImportStep.LeanCodegen_CompCert_V318_Concrete_Value_pointer b o =>
      Vptr (positive_of_lean b) (Ptrofs.of_int64 (uint64_of_lean o))
  end.

Lemma val_of_to (v : val) : val_of_lean (val_to_lean v) = v.
Proof.
  destruct v; cbn [val_to_lean val_of_lean];
    rewrite ?uint32_of_to, ?uint64_of_to, ?Float.of_to_bits, ?Float32.of_to_bits,
      ?positive_of_to, ?Ptrofs.of_int64_to_int64 by reflexivity; reflexivity.
Qed.

Lemma val_to_of (v : LValue) : val_to_lean (val_of_lean v) = v.
Proof.
  destruct v; cbn [val_to_lean val_of_lean];
    rewrite ?Float.to_of_bits, ?Float32.to_of_bits, ?Ptrofs.to_int64_of_int64 by reflexivity;
    rewrite ?uint32_to_of, ?uint64_to_of, ?positive_to_of; reflexivity.
Qed.

(** [val_to_lean] is a bijection. *)
Lemma val_to_lean_injective v1 v2 : val_to_lean v1 = val_to_lean v2 -> v1 = v2.
Proof. intro h. rewrite <- (val_of_to v1), <- (val_of_to v2), h. reflexivity. Qed.
Lemma val_to_lean_surjective v : exists u, val_to_lean u = v.
Proof. exists (val_of_lean v). apply val_to_of. Qed.
