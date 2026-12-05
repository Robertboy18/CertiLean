(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** The imported Lean hypothesis [ProgramInput.OffsetsInRange] (an SProp,
    [LeanCodegen/EndToEnd/ExportOffsets.lean]) implies Rocq's
    [program_in_range] (a Prop, Program.v) of the same input (README.md,
    lemma L4).

    The step from SProp to Prop needs no [Box], squash or inhabitation
    argument: [program_in_range] is a [Forall] over a list, so it is built by
    induction on the list and needs only Lean's [List.Mem] at each element.
    The two bounds of an [addressOf] offset are the projections of a Lean
    [And]; each is turned into a [Z] inequality through the Boolean of Lean's
    [Int.decLe] and [Int.decLt] ([decide_le] and [decide_lt], Memory.v),
    whose [false] case contradicts the bound.  Lean's [2 ^ 64 : Int] is
    [Z.of_N (2 ^ 64)] through the equations of [Int.pow] and [Nat.pow]. *)
From Stdlib Require Import ZArith NArith Lia List.
From compcert Require Import Coqlib Integers AST Ctypes.
From LeanImport Require Lean.
Require Bridge.ImportStep.
Require Import Bridge.Types Bridge.Expr Bridge.Stmt Bridge.Value Bridge.Program Bridge.Memory.
Module L := Bridge.ImportStep.

Local Abbreviation decide := (L.Decidable_decide _).

(** A [Forall] over the Rocq image of a Lean list from a property of every
    member of the Lean list. *)
Lemma forall_mem_Forall {A : Type} (P : A -> SProp) (Q : A -> Prop) (l : L.List_inst1 A) :
  (forall x, P x -> Q x) -> (forall x, L.List_Mem_inst1 A x l -> P x) -> Forall Q (list_of_lean (fun x => x) l).
Proof.
  intros PQ. induction l as [|a l IH]; intros h; constructor.
  - apply PQ, h. apply L.List_Mem_head_inst1.
  - apply IH. intros x m. apply h. apply L.List_Mem_tail_inst1. exact m.
Qed.

(** Lean's [a <= b] and [a < b] on [Int] give the same inequalities in [Z]. *)
Lemma Int_le_Z (a b : L.Int) : L.LE_le_inst1 L.Int L.Int_instLEInt a b -> (Z_of_lean a <= Z_of_lean b)%Z.
Proof.
  intros h. destruct (bool_of_lean (decide (L.Int_decLe a b))) eqn:E.
  - rewrite decide_le in E. apply Z.leb_le. exact E.
  - destruct (decide_false _ _ E h).
Qed.

Lemma Int_lt_Z (a b : L.Int) : L.LT_lt_inst1 L.Int L.Int_instLTInt a b -> (Z_of_lean a < Z_of_lean b)%Z.
Proof.
  intros h. destruct (bool_of_lean (decide (L.Int_decLt a b))) eqn:E.
  - rewrite decide_lt in E. apply Z.ltb_lt. exact E.
  - destruct (decide_false _ _ E h).
Qed.

(** Lean's [(a : Int) ^ b] is [Z.of_N (a ^ b)]. *)
Lemma Z_of_lean_int_pow (a b : Lean.Nat) :
  Z_of_lean (L.HPow_hPow_inst7 L.Int Lean.Nat L.Int (L.instHPow_inst3 L.Int Lean.Nat (L.instPowNat_inst1 L.Int L.Int_instNatPow))
    (L.OfNat_ofNat_inst1 L.Int a (L.instOfNat a)) b) = Z.of_N (Lean.N_of_Nat a ^ Lean.N_of_Nat b).
Proof.
  change (Z_of_lean (L.Int_ofNat (L.Nat_pow a b)) = Z.of_N (Lean.N_of_Nat a ^ Lean.N_of_Nat b)).
  cbn [Z_of_lean]. rewrite N_of_Nat_pow. reflexivity.
Qed.

(** [InitData.OffsetInRange d] implies [offset_in_range d]. *)
Lemma offset_in_range_of_lean (d : L.LeanCodegen_CompCert_V318_Clight_InitData) :
  L.LeanCodegen_CompCert_V318_Clight_InitData_OffsetInRange d -> offset_in_range d.
Proof.
  destruct d; intros h; try exact I.
  pose proof (Int_le_Z _ _ (Lean.left _ _ h)) as h0.
  pose proof (Int_lt_Z _ _ (Lean.right _ _ h)) as h1.
  rewrite Z_of_lean_int_pow in h1.
  cbn [offset_in_range]. rewrite ptrofs_modulus_eq.
  split; [exact h0|]. eapply Z.lt_le_trans; [exact h1|]. apply Z.eq_le_incl. vm_compute. reflexivity.
Qed.

(** [GlobDef.OffsetsInRange d] implies [globdef_in_range d]. *)
Lemma globdef_in_range_of_lean (d : L.LeanCodegen_CompCert_V318_Clight_GlobDef) :
  L.LeanCodegen_CompCert_V318_Clight_GlobDef_OffsetsInRange d -> globdef_in_range d.
Proof.
  destruct d as [f|v]; intros h; [exact I|].
  exact (forall_mem_Forall _ _ _ offset_in_range_of_lean h).
Qed.

(** [ProgramInput.OffsetsInRange u] implies [program_in_range u]. *)
Theorem program_in_range_of_lean (u : L.LeanCodegen_CompCert_V318_Clight_ProgramInput) :
  L.LeanCodegen_CompCert_V318_Clight_ProgramInput_OffsetsInRange u -> program_in_range u.
Proof.
  intros h. exact (forall_mem_Forall _ _ _ (fun e => globdef_in_range_of_lean (L.snd3 _ _ e)) h).
Qed.
