(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** (B1) The [progInB] field of [CheckAtTwins] (audit/bridge/h/b1/CheckB.v:125) over the generated twins, with
    its relation PROVED for every input and every pair of header twins, and the [CheckAtTwins] module over the
    generated twins as a functor of the three twins that the generator does not give yet.


    [Closing.Input.program] (LeanCodegen/EndToEnd/Closing.lean:264) is [valid.definedProgram (Config.lp64WithFacts
    inlineClosure) checks header_eq], whose input is ([Evaluation.Valid.definedCertificate],
    LeanCodegen/EndToEnd/DefinedHeader.lean:216-243) [Program.assembled facts.helpers input.header e.lowered
    (strings e) cfg.main] at [cfg := Config.lp64With inlineClosure], [facts := Config.lp64WithFacts inlineClosure],
    [e := input.evaluation] ([BoxA_progIn_unfold], by conversion).  The generator refuses [Closing.Input.program] because
    [Config.lp64With] reaches [LP64ClightContext.context], a function value; but the program needs only two fields
    of the configuration and its facts, and each is a closed term for each value of [inlineClosure]
    (LeanCodegen/EndToEnd/Config.lean:121-176):
    - [facts.helpers] is [lp64Helpers] for both values ([BoxA_helpers]); the generator gives [lp64Helpers__B]/[__R];
    - [facts.header] is [lp64Header] for [false] and [lp64InlineClosureHeader] for [true]; the generator refuses
      both ("the translation printed over 200000000 bytes of imported text", hrow2/ref19.json).  [BoxA_hdrB] takes
      their twins as arguments [hB], [hiB], with their relations [hR], [hiR];
    - [cfg.main] is an [Ident] (not twinned), kept as the imported term.
    [Closing.Input.header] (Closing.lean:199) is [bif filtered then header.withoutDefined
    evaluation.lowered.definitions else header] ([BoxA_header_unfold]); [BoxA_headerB] is that match over the generated
    [filtered__B], [inlineClosure__B], [HeaderBoundary.withoutDefined__B], [LoweredTranslationUnit.definitions__B],
    [Evaluation.lowered__B] and [Closing.Input.evaluation__B].  [BoxA_progInB] applies the generated
    [Program.assembled__B] to [lp64Helpers__B], [BoxA_headerB], the generated [Evaluation.lowered__B] and
    [Evaluation.Valid.strings__B].  [BoxA_progInB__R] is its relation, by rewriting with the twin relations and the
    two lemmas above, for every input twin and every [hB], [hiB] with [hR], [hiR]: no extensionality, no assumed
    relation.

    [BoxGoals] states the three missing twins as exact goals: [inputB] ([Certificate.input?], refused by the
    generator: "needs refused LeanCodegen.EndToEnd.EntryCheck.inputOf"), and [lp64HeaderB], [lp64InlineClosureHeaderB]
    with their relations.  [BoxCheckAt G] is the [CheckAtTwins] module over the twin types for any [G : BoxGoals]:
    [progInB] is [BoxA_progInB] at G's header twins, [inputB] is G's, and the other four fields are b1/BoxTwins.v's.
    [BoxCheckBG G] applies [CheckB] to it, so [entry_h_of_checkAtB] holds over the generated twins for every instance of
    [BoxGoals].  One instance exists, [BoxGoalsE BoxGoalsIE] (b1/BoxCheckAtE.v, b1/BoxCheckAtI.v); its [inputB]
    computes [Certificate.input?] through the import at the decoded certificate, not by a twin (goal G1 of h/README.md is not
    twinned).  No release theorem uses this file.

    No axiom, no Parameter outside the module type [BoxGoals], no [vm_compute], no [native_compute]. *)
From LeanImport Require Import Lean.
From Stdlib Require Import NArith.
Require Import HB1.Lit.
Require Import HRow.H1.
Require Import HB1.CheckB.
Require Import HB1.BoxT19.
Require Import HB1.BoxTwins.
Local Close Scope lean_scope.
Unset Primitive Projections.
Unset Asymmetric Patterns.
Set Printing Width 200.

(* The two header literals, the helper literal and the three leaves of the program: conversion unfolds the
   program's spine first and never these. *)
Local Strategy opaque [LeanCodegen_EndToEnd_lp64Header LeanCodegen_EndToEnd_lp64InlineClosureHeader
  LeanCodegen_EndToEnd_lp64Helpers LeanCodegen_EmitC_Program_assembled
  LeanCodegen_EmitC_Program_HeaderBoundary_withoutDefined LeanCodegen_EndToEnd_Evaluation_Valid_strings].

(** Abbreviations (no new constant). *)
Local Notation HBB := LeanCodegen_EmitC_Program_HeaderBoundary__B.
Local Notation decHB := dec__LeanCodegen_EmitC_Program_HeaderBoundary.
Local Notation InB := LeanCodegen_EndToEnd_Closing_Input__B.
Local Notation ckInput := LeanCodegen_EndToEnd_Closing_Input.
Local Notation decIn := dec__LeanCodegen_EndToEnd_Closing_Input.
Local Notation evB := LeanCodegen_EndToEnd_Closing_Input_evaluation__B.
Local Notation decEv := dec__LeanCodegen_EndToEnd_Evaluation.
Local Notation PIB := LeanCodegen_CompCert_V318_Clight_ProgramInput__B.
Local Notation decPI := dec__LeanCodegen_CompCert_V318_Clight_ProgramInput.
Local Notation CtB := LeanCodegen_EndToEnd_EntryCheck_Certificate__B.
Local Notation decCt := dec__LeanCodegen_EndToEnd_EntryCheck_Certificate.
Local Notation cfgW ic := (LeanCodegen_EndToEnd_Config_lp64With ic).
Local Notation factsW ic := (LeanCodegen_EndToEnd_Config_lp64WithFacts ic).
Local Notation headerW ic := (@LeanCodegen_EndToEnd_Config_Facts_header (cfgW ic) (factsW ic)).
Local Notation ckProgIn i :=
  (LeanCodegen_CompCert_V318_Concrete_CheckedProgram_input (LeanCodegen_EndToEnd_Closing_Input_program i)).

(** The header of [Config.lp64WithFacts ic] over two header twins. *)
Definition BoxA_hdrB (hB hiB : HBB) (ic : Bool) : HBB :=
  match ic with
  | Bool_false => hB
  | Bool_true => hiB
  end.

Lemma BoxA_hdrB__R (hB hiB : HBB) (hR : Logic.eq (decHB hB) LeanCodegen_EndToEnd_lp64Header)
    (hiR : Logic.eq (decHB hiB) LeanCodegen_EndToEnd_lp64InlineClosureHeader) (ic : Bool) :
  Logic.eq (decHB (BoxA_hdrB hB hiB ic)) (headerW ic).
Proof. destruct ic; [exact hR | exact hiR]. Qed.

(** The helpers of [Config.lp64WithFacts ic] are [lp64Helpers], for both values of [ic]. *)
Lemma BoxA_helpers (ic : Bool) :
  Logic.eq LeanCodegen_EndToEnd_lp64Helpers (@LeanCodegen_EndToEnd_Config_Facts_helpers (cfgW ic) (factsW ic)).
Proof. destruct ic; reflexivity. Qed.

(** [Closing.Input.header] as a match on [filtered]. *)
Lemma BoxA_header_unfold (i : ckInput) :
  Logic.eq (LeanCodegen_EndToEnd_Closing_Input_header i)
    (match LeanCodegen_EndToEnd_Closing_Input_filtered i with
     | Bool_false => headerW (LeanCodegen_EndToEnd_Closing_Input_inlineClosure i)
     | Bool_true =>
         LeanCodegen_EmitC_Program_HeaderBoundary_withoutDefined (headerW (LeanCodegen_EndToEnd_Closing_Input_inlineClosure i))
           (LeanCodegen_EmitC_ToClight_LoweredTranslationUnit_definitions
              (LeanCodegen_EndToEnd_Evaluation_lowered (LeanCodegen_EndToEnd_Closing_Input_evaluation i)))
     end).
Proof.
  unfold LeanCodegen_EndToEnd_Closing_Input_header; cbv beta.
  destruct (LeanCodegen_EndToEnd_Closing_Input_filtered i); reflexivity.
Qed.

(** [Closing.Input.header] over the twins, for every pair of header twins. *)
Definition BoxA_headerB (hB hiB : HBB) (iB : InB) : HBB :=
  match LeanCodegen_EndToEnd_Closing_Input_filtered__B iB with
  | Bool_false => BoxA_hdrB hB hiB (LeanCodegen_EndToEnd_Closing_Input_inlineClosure__B iB)
  | Bool_true =>
      LeanCodegen_EmitC_Program_HeaderBoundary_withoutDefined__B
        (BoxA_hdrB hB hiB (LeanCodegen_EndToEnd_Closing_Input_inlineClosure__B iB))
        (LeanCodegen_EmitC_ToClight_LoweredTranslationUnit_definitions__B
           (LeanCodegen_EndToEnd_Evaluation_lowered__B (evB iB)))
  end.

Lemma BoxA_headerB__R (hB hiB : HBB) (hR : Logic.eq (decHB hB) LeanCodegen_EndToEnd_lp64Header)
    (hiR : Logic.eq (decHB hiB) LeanCodegen_EndToEnd_lp64InlineClosureHeader) (iB : InB) :
  Logic.eq (decHB (BoxA_headerB hB hiB iB)) (LeanCodegen_EndToEnd_Closing_Input_header (decIn iB)).
Proof.
  rewrite BoxA_header_unfold, <- (LeanCodegen_EndToEnd_Closing_Input_filtered__R iB).
  unfold BoxA_headerB.
  destruct (LeanCodegen_EndToEnd_Closing_Input_filtered__B iB); cbv beta iota;
    rewrite ?LeanCodegen_EmitC_Program_HeaderBoundary_withoutDefined__R,
      ?LeanCodegen_EmitC_ToClight_LoweredTranslationUnit_definitions__R, ?LeanCodegen_EndToEnd_Evaluation_lowered__R,
      ?LeanCodegen_EndToEnd_Closing_Input_evaluation__R, (BoxA_hdrB__R hB hiB hR hiR),
      (LeanCodegen_EndToEnd_Closing_Input_inlineClosure__R iB);
    reflexivity.
Qed.

(** [Closing.Input.program]'s input over the twins, for every pair of header twins. *)
Definition BoxA_progInB (hB hiB : HBB) (iB : InB) : PIB :=
  LeanCodegen_EmitC_Program_assembled__B LeanCodegen_EndToEnd_lp64Helpers__B (BoxA_headerB hB hiB iB)
    (LeanCodegen_EndToEnd_Evaluation_lowered (decEv (evB iB))) (LeanCodegen_EndToEnd_Evaluation_lowered__B (evB iB))
    (LeanCodegen_EndToEnd_Evaluation_lowered__R (evB iB))
    (LeanCodegen_EndToEnd_Evaluation_Valid_strings__B (decEv (evB iB)) (evB iB) Logic.eq_refl)
    (LeanCodegen_EndToEnd_Config_main (cfgW (LeanCodegen_EndToEnd_Closing_Input_inlineClosure__B iB))).

(** [Closing.Input.program]'s input is [Program.assembled] of the facts' helpers, the input's header, the lowered
    unit, its strings and [main] (by conversion: [definedProgram] and [definedCertificate] are records). *)
Lemma BoxA_progIn_unfold (i : ckInput) :
  Logic.eq (ckProgIn i)
    (LeanCodegen_EmitC_Program_assembled
       (@LeanCodegen_EndToEnd_Config_Facts_helpers (cfgW (LeanCodegen_EndToEnd_Closing_Input_inlineClosure i))
          (factsW (LeanCodegen_EndToEnd_Closing_Input_inlineClosure i)))
       (LeanCodegen_EndToEnd_Closing_Input_header i)
       (LeanCodegen_EndToEnd_Evaluation_lowered (LeanCodegen_EndToEnd_Closing_Input_evaluation i))
       (LeanCodegen_EndToEnd_Evaluation_Valid_strings (LeanCodegen_EndToEnd_Closing_Input_evaluation i))
       (LeanCodegen_EndToEnd_Config_main (cfgW (LeanCodegen_EndToEnd_Closing_Input_inlineClosure i)))).
Proof. reflexivity. Qed.

Lemma BoxA_progInB__R (hB hiB : HBB) (hR : Logic.eq (decHB hB) LeanCodegen_EndToEnd_lp64Header)
    (hiR : Logic.eq (decHB hiB) LeanCodegen_EndToEnd_lp64InlineClosureHeader) (iB : InB) :
  Logic.eq (decPI (BoxA_progInB hB hiB iB)) (ckProgIn (decIn iB)).
Proof.
  unfold BoxA_progInB.
  rewrite LeanCodegen_EmitC_Program_assembled__R, (BoxA_headerB__R hB hiB hR hiR iB),
    LeanCodegen_EndToEnd_Evaluation_Valid_strings__R, LeanCodegen_EndToEnd_lp64Helpers__R,
    (LeanCodegen_EndToEnd_Closing_Input_evaluation__R iB), (LeanCodegen_EndToEnd_Closing_Input_inlineClosure__R iB),
    (BoxA_helpers (LeanCodegen_EndToEnd_Closing_Input_inlineClosure (decIn iB))).
  exact (Logic.eq_sym (BoxA_progIn_unfold (decIn iB))).
Qed.

(** The twins that the generator does not give yet, as exact goals. *)
Module Type BoxGoals.
  Parameter inputB : CtB -> @Option_inst1 InB.
  Parameter inputB__R : forall cB : CtB,
    Logic.eq (CheckB_optmap InB ckInput decIn (inputB cB)) (LeanCodegen_EndToEnd_EntryCheck_Certificate_input__q (decCt cB)).
  Parameter lp64HeaderB : HBB.
  Parameter lp64HeaderB__R : Logic.eq (decHB lp64HeaderB) LeanCodegen_EndToEnd_lp64Header.
  Parameter lp64InlineClosureHeaderB : HBB.
  Parameter lp64InlineClosureHeaderB__R : Logic.eq (decHB lp64InlineClosureHeaderB) LeanCodegen_EndToEnd_lp64InlineClosureHeader.
End BoxGoals.

(** The six fields of [CheckAtTwins] over the generated twins, for every instance of [BoxGoals]. *)
Module BoxCheckAt (G : BoxGoals) <: CheckAtTwins.
  Definition ScalarB : Type := LeanCodegen_Runtime_Scalar__B.
  Definition decScalar (x : ScalarB) : LeanCodegen_Runtime_Scalar := dec__LeanCodegen_Runtime_Scalar x.
  Definition UInt32B : Type := UInt32__B.
  Definition decUInt32 (x : UInt32B) : UInt32 := dec__UInt32 x.
  Definition CertB : Type := LeanCodegen_EndToEnd_EntryCheck_Certificate__B.
  Definition decCert (x : CertB) : LeanCodegen_EndToEnd_EntryCheck_Certificate := dec__LeanCodegen_EndToEnd_EntryCheck_Certificate x.
  Definition InputB : Type := InB.
  Definition decInput (x : InputB) : ckInput := decIn x.
  Definition RouteB : Type := LeanCodegen_EndToEnd_EntryCheck_Route__B.
  Definition decRoute (x : RouteB) : LeanCodegen_EndToEnd_EntryCheck_Route := dec__LeanCodegen_EndToEnd_EntryCheck_Route x.
  Definition PInputB : Type := PIB.
  Definition decPInput (x : PInputB) : LeanCodegen_CompCert_V318_Clight_ProgramInput := decPI x.
  Definition FnB : Type := LeanCodegen_CompCert_V318_Clight_Function__B.
  Definition decFn (x : FnB) : LeanCodegen_CompCert_V318_Clight_Function := dec__LeanCodegen_CompCert_V318_Clight_Function x.

  Definition inputB (cB : CertB) : @Option_inst1 InputB := G.inputB cB.
  Lemma inputB__R (cB : CertB) :
    Logic.eq (CheckB_optmap InputB ckInput decInput (inputB cB)) (LeanCodegen_EndToEnd_EntryCheck_Certificate_input__q (decCert cB)).
  Proof. exact (G.inputB__R cB). Qed.
  Definition routeB (cB : CertB) : RouteB := BoxT_routeB cB.
  Lemma routeB__R (cB : CertB) :
    Logic.eq (decRoute (routeB cB)) (LeanCodegen_EndToEnd_EntryCheck_Certificate_route (decCert cB)).
  Proof. exact (BoxT_routeB__R cB). Qed.
  Definition routeCheckAtB (e : LeanCodegen_CompCert_V318_Clight_Ident) (aB : @List_inst1 ScalarB) (rB : ScalarB)
      (wB : UInt32B) (iB : InputB) (tB : RouteB) : Bool :=
    BoxT_routeCheckAtB e aB rB wB iB tB.
  Lemma routeCheckAtB__R (e : LeanCodegen_CompCert_V318_Clight_Ident) (aB : @List_inst1 ScalarB) (rB : ScalarB)
      (wB : UInt32B) (iB : InputB) (tB : RouteB) :
    Logic.eq (routeCheckAtB e aB rB wB iB tB)
      (LeanCodegen_EndToEnd_EntryCheck_routeCheckAt e (CheckB_listmap ScalarB LeanCodegen_Runtime_Scalar decScalar aB)
         (decScalar rB) (decUInt32 wB) (decInput iB) (decRoute tB)).
  Proof. exact (BoxT_routeCheckAtB__R e aB rB wB iB tB). Qed.
  Definition progInB (iB : InputB) : PInputB := BoxA_progInB G.lp64HeaderB G.lp64InlineClosureHeaderB iB.
  Lemma progInB__R (iB : InputB) : Logic.eq (decPInput (progInB iB)) (ckProgIn (decInput iB)).
  Proof. exact (BoxA_progInB__R _ _ G.lp64HeaderB__R G.lp64InlineClosureHeaderB__R iB). Qed.
  Definition identB (iB : InputB) : LeanCodegen_CompCert_V318_Clight_Ident := BoxT_identB iB.
  Lemma identB__R (iB : InputB) : Logic.eq (identB iB) (LeanCodegen_EndToEnd_Closing_Input_identifier (decInput iB)).
  Proof. exact (BoxT_identB__R iB). Qed.
  Definition fnB (iB : InputB) : FnB := BoxT_fnB iB.
  Lemma fnB__R (iB : InputB) : Logic.eq (decFn (fnB iB)) (LeanCodegen_EndToEnd_Closing_Input_function (decInput iB)).
  Proof. exact (BoxT_fnB__R iB). Qed.
End BoxCheckAt.

(** [CheckB] over the generated twins: [checkAtB], its relation and soundness, and [entry_h_of_checkAtB], for every
    instance of [BoxGoals]. *)
Module BoxCheckBG (G : BoxGoals).
  Module T := BoxCheckAt G.
  Module C := CheckB T.
End BoxCheckBG.
