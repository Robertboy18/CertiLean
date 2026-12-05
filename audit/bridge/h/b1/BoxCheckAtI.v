(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** (B1) The sixth field of [CheckAtTwins] (audit/bridge/h/b1/CheckB.v:125), [inputB], over the generated twins by
    the encoder, and the closed module of type [CheckAtTwins] over the generated twins with all six fields.


    [BoxI_inputB cB] is the encoder's twin of [Certificate.input?] at the decoded certificate (b1/BoxEncI.v, generated
    by b1/mkenc.py from the twins' decoders in b1/BoxT19.v for the types under [Closing.Input] that b1/BoxEnc.v does not
    have), and [BoxI_inputB__R] is the encoder's proof, through [BoxI_optmap] ([CheckB_optmap] and
    [Option_inst1__map] agree at every option, by cases).  Both hold for every twin certificate, so for every program.

    This [inputB] computes [Certificate.input?] at the decoded certificate through the import, then encodes the
    result: its value is a twin, its cost is the import's.  The generator refuses the twin of [Certificate.input?]
    itself ("needs refused LeanCodegen.EndToEnd.EntryCheck.inputOf", goal G1 of h/README.md).  A row computes [checkAtB] through
    [inputB], so a release row closed by computation still needs that twin, and no release theorem uses this file.

    [BoxGoalsIE] is the instance of [BoxGoalsI] (b1/BoxCheckAtE.v) at this [inputB], and [BoxCheckI] is
    [BoxCheckBE BoxGoalsIE]: [BoxCheckI.B.T] is a module of type [CheckAtTwins] over the twin types with all six
    fields given and their relations proved, and [BoxCheckI.B.C.entry_h_of_checkAtB] is [CheckB]'s theorem at it, a
    closed constant (no functor argument left).

    No axiom, no Parameter, no [vm_compute], no [native_compute]. *)
From LeanImport Require Import Lean.
From Stdlib Require Import NArith.
Require Import HB1.Lit.
Require Import HRow.H1.
Require Import HB1.CheckB.
Require Import HB1.BoxT19.
Require Import HB1.BoxEnc.
Require Import HB1.BoxEncI.
Require Import HB1.BoxCheckAt.
Require Import HB1.BoxCheckAtE.
Local Close Scope lean_scope.
Unset Primitive Projections.
Unset Asymmetric Patterns.
Set Printing Width 200.

(** [CheckB_optmap] (CheckB.v) and the generated [Option_inst1__map] are the same map, at every option. *)
Definition BoxI_optmap (A B : Type) (f : A -> B) (o : @Option_inst1 A) :
    Logic.eq (CheckB_optmap A B f o) (Option_inst1__map A B f o) :=
  match o as o0 return Logic.eq (CheckB_optmap A B f o0) (Option_inst1__map A B f o0) with
  | @Option_none_inst1 _ => Logic.eq_refl
  | @Option_some_inst1 _ y => Logic.eq_refl
  end.

(** The encoding of [Certificate.input?] at the decoded certificate. *)
Definition BoxI_inputE (cB : LeanCodegen_EndToEnd_EntryCheck_Certificate__B) :
    @Specif.sig (@Option_inst1 LeanCodegen_EndToEnd_Closing_Input__B)
      (fun a : @Option_inst1 LeanCodegen_EndToEnd_Closing_Input__B =>
         Logic.eq (Option_inst1__map LeanCodegen_EndToEnd_Closing_Input__B LeanCodegen_EndToEnd_Closing_Input
                     dec__LeanCodegen_EndToEnd_Closing_Input a)
           (LeanCodegen_EndToEnd_EntryCheck_Certificate_input__q (dec__LeanCodegen_EndToEnd_EntryCheck_Certificate cB))) :=
  B1E_option LeanCodegen_EndToEnd_Closing_Input__B LeanCodegen_EndToEnd_Closing_Input
    dec__LeanCodegen_EndToEnd_Closing_Input enc__LeanCodegen_EndToEnd_Closing_Input
    (LeanCodegen_EndToEnd_EntryCheck_Certificate_input__q (dec__LeanCodegen_EndToEnd_EntryCheck_Certificate cB)).

(* Conversion never unfolds the encoding below (its head normal form runs the import at a variable). *)
Local Strategy opaque [BoxI_inputE].

(** The sixth field: the twin of [Certificate.input?], and its relation. *)
Definition BoxI_inputB (cB : LeanCodegen_EndToEnd_EntryCheck_Certificate__B) :
    @Option_inst1 LeanCodegen_EndToEnd_Closing_Input__B :=
  Specif.proj1_sig (BoxI_inputE cB).

Local Strategy expand [BoxI_inputB].

Definition BoxI_inputB__R (cB : LeanCodegen_EndToEnd_EntryCheck_Certificate__B) :
    Logic.eq (CheckB_optmap LeanCodegen_EndToEnd_Closing_Input__B LeanCodegen_EndToEnd_Closing_Input
                dec__LeanCodegen_EndToEnd_Closing_Input (BoxI_inputB cB))
      (LeanCodegen_EndToEnd_EntryCheck_Certificate_input__q (dec__LeanCodegen_EndToEnd_EntryCheck_Certificate cB)) :=
  Logic.eq_trans
    (BoxI_optmap LeanCodegen_EndToEnd_Closing_Input__B LeanCodegen_EndToEnd_Closing_Input
       dec__LeanCodegen_EndToEnd_Closing_Input (BoxI_inputB cB))
    (Specif.proj2_sig (BoxI_inputE cB)).

(* The module fields below are these constants: conversion unfolds the field, never them. *)
Local Strategy opaque [BoxI_inputB].

(** The instance of [BoxGoalsI]. *)
Module BoxGoalsIE <: BoxGoalsI.
  Definition inputB := BoxI_inputB.
  Definition inputB__R := BoxI_inputB__R.
End BoxGoalsIE.

(** The closed module: [BoxCheckI.B.T <: CheckAtTwins] over the generated twins (all six fields), [BoxCheckI.B.C] is [CheckB]
    at it ([checkAtB], [checkAtB__R], [checkAtB_sound], [targetB], [targetB__R], [targetB_sound], [checkB_sound],
    [entry_h_of_checkAtB]). *)
Module BoxCheckI := BoxCheckBE BoxGoalsIE.
