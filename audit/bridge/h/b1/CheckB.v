(* SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)
(** (B1) [checkAtB] and [checkAtB_sound]: the binary check of the entry run and its soundness for every program.


    The release theorem [release_checked] (audit/bridge/certify/params/release/ReleaseMake.v:205) takes
    [h : Lean.eq (check e c) Bool_true], with [check] the imported [BridgeGeneralEntry.Entry.check]
    (audit/bridge/compose/GeneralEntryStatement.lean:228), that is [EntryCheck.check] at the entry's fields.
    Rocq's kernel cannot convert [check] to [Bool_true] on the import's unary [Nat] (audit/bridge/h/README.md).
    This file gives the other route: a binary checker [checkAtB] and the theorems that take its [Bool_true]
    to [h].

    [checkAt] (LeanCodegen/EndToEnd/EntryCheck.lean:1184) is [match certificate.input? with some i =>
    routeCheckAt entry arguments result word i certificate.route | none => false]. Its parts are twinned by
    the twin generator in the relation form of its files ([f__R : Logic.eq (dec (f__B x)) (f (dec x))], with the
    maps [Option_inst1__map] and [List_inst1__map] of the twin files). [CheckAtTwins] is that interface for
    the parts [checkAt] and [Certificate.target?] (:1175) use: the twin types and their decoders, the twins
    of [Certificate.input?], [Certificate.route] and [routeCheckAt], and of the program input, identifier
    and function of a [Closing.Input]. The functor [CheckB] defines, for every instance:

    - [checkAtB], [checkAt]'s match over the twins, and [checkAtB__R]: it equals the imported [checkAt] at the
      decoded arguments, for every entry, arguments, result, word and certificate;
    - [checkAtB_sound]: [checkAtB ... = Bool_true] gives [Lean.eq (checkAt ...) Bool_true];
    - [targetB], [targetB__R] and [targetB_sound], the same for [Certificate.target?];
    - [checkB_sound]: the two give [Lean.eq (check ...) Bool_true], through the imported
      [BridgeH.check_of_checkAt] (audit/bridge/h/BridgeH.lean:34);
    - [entry_h_of_checkAtB]: [Lean.eq (BridgeGeneralEntry_Entry_check E C) Bool_true], the release's [h], from
      the two computations and the [Logic.eq] of each decoded value to the entry's field.

    These cover every program: no premise names a row. How fast [checkAtB] computes, and so whether a row's
    premises close by [reflexivity], depends on the instance (the generated twins), not on this file.
    [IdTwins] is an instance (every twin type the imported type, every decoder the identity), so the
    interface is satisfiable; [CheckB_Id] is the functor at it.

    No axiom, no [vm_compute], no [native_compute]. *)
From LeanImport Require Import Lean.
Require Import HB1.Lit.
Require Import HRow.H1.
Local Close Scope lean_scope.
Unset Primitive Projections.
Unset Asymmetric Patterns.
Set Printing Width 200.

(** The imported constants, by their Rocq names (abbreviations only: no new constant). *)
Local Notation ckCert := LeanCodegen_EndToEnd_EntryCheck_Certificate.
Local Notation ckInput := LeanCodegen_EndToEnd_Closing_Input.
Local Notation ckRoute := LeanCodegen_EndToEnd_EntryCheck_Route.
Local Notation ckIdent := LeanCodegen_CompCert_V318_Clight_Ident.
Local Notation ckScalar := LeanCodegen_Runtime_Scalar.
Local Notation ckPInput := LeanCodegen_CompCert_V318_Clight_ProgramInput.
Local Notation ckFn := LeanCodegen_CompCert_V318_Clight_Function.
Local Notation ckCheckAt := LeanCodegen_EndToEnd_EntryCheck_checkAt.
Local Notation ckCheck := LeanCodegen_EndToEnd_EntryCheck_check.
Local Notation ckRouteCheckAt := LeanCodegen_EndToEnd_EntryCheck_routeCheckAt.
Local Notation ckInputQ := LeanCodegen_EndToEnd_EntryCheck_Certificate_input__q.
Local Notation ckTargetQ := LeanCodegen_EndToEnd_EntryCheck_Certificate_target__q.
Local Notation ckCRoute := LeanCodegen_EndToEnd_EntryCheck_Certificate_route.
Local Notation ckProgIn i :=
  (LeanCodegen_CompCert_V318_Concrete_CheckedProgram_input (LeanCodegen_EndToEnd_Closing_Input_program i)).
Local Notation ckIdentOf := LeanCodegen_EndToEnd_Closing_Input_identifier.
Local Notation ckFnOf := LeanCodegen_EndToEnd_Closing_Input_function.

About LeanCodegen_EndToEnd_EntryCheck_checkAt.
About LeanCodegen_EndToEnd_EntryCheck_Certificate_target__q.
About BridgeH_check_of_checkAt.
About BridgeGeneralEntry_Entry_check.

(** No lemma here needs [routeCheckAt] or the pipeline [Certificate.input?] unfolded: the kernel unfolds them
    last (they reach about 1400 definitions). *)
Local Strategy opaque [LeanCodegen_EndToEnd_EntryCheck_routeCheckAt LeanCodegen_EndToEnd_EntryCheck_Certificate_input__q].

(** The maps of the twin files (the bodies of the generated [Option_inst1__map], [Prod_inst3__map] and
    [List_inst1__map], so each is convertible to the generated map by unfolding). *)
Definition CheckB_optmap (A0 B0 : Type) (f0 : A0 -> B0) : (@Option_inst1 A0) -> (@Option_inst1 B0) :=
  fun (x : (@Option_inst1 A0)) => match x with
  | @Option_none_inst1 _ => @Option_none_inst1 B0
  | @Option_some_inst1 _ y0 => @Option_some_inst1 B0 (f0 y0)
  end.

Definition CheckB_listmap (A0 B0 : Type) (f0 : A0 -> B0) : (@List_inst1 A0) -> (@List_inst1 B0) :=
  fix go (x : (@List_inst1 A0)) : (@List_inst1 B0) := match x with
  | @List_nil_inst1 _ => @List_nil_inst1 B0
  | @List_cons_inst1 _ y0 y1 => @List_cons_inst1 B0 (f0 y0) (go y1)
  end.

Fixpoint CheckB_listmap_id (A : Type) (l : @List_inst1 A) {struct l} :
    Logic.eq (CheckB_listmap A A (fun x => x) l) l :=
  match l return Logic.eq (CheckB_listmap A A (fun x => x) l) l with
  | @List_nil_inst1 _ => Logic.eq_refl
  | @List_cons_inst1 _ y t => Logic.f_equal (@List_cons_inst1 A y) (CheckB_listmap_id A t)
  end.

(** [checkAt] and [Certificate.target?] by cases on [Certificate.input?], for every argument. *)
Lemma CheckB_checkAt_unfold (e : ckIdent) (a : @List_inst1 ckScalar) (r : ckScalar) (w : UInt32) (c : ckCert) :
  Logic.eq (ckCheckAt e a r w c)
    (match ckInputQ c with
     | @Option_some_inst1 _ i => ckRouteCheckAt e a r w i (ckCRoute c)
     | @Option_none_inst1 _ => Bool_false
     end).
Proof.
  unfold LeanCodegen_EndToEnd_EntryCheck_checkAt; cbv beta.
  destruct (LeanCodegen_EndToEnd_EntryCheck_Certificate_input__q c); reflexivity.
Qed.

Lemma CheckB_target_unfold (c : ckCert) :
  Logic.eq (ckTargetQ c)
    (match ckInputQ c with
     | @Option_some_inst1 _ i =>
         @Option_some_inst1 _ (@Prod_mk_inst3 _ _ (ckProgIn i) (@Prod_mk_inst3 _ _ (ckIdentOf i) (ckFnOf i)))
     | @Option_none_inst1 _ => @Option_none_inst1 _
     end).
Proof.
  unfold LeanCodegen_EndToEnd_EntryCheck_Certificate_target__q; cbv beta.
  destruct (LeanCodegen_EndToEnd_EntryCheck_Certificate_input__q c); reflexivity.
Qed.

(** [check] at equal arguments, by case analysis on the six equalities (no conversion of [check]). *)
Lemma CheckB_check_congr (p p' : ckPInput) (i e : ckIdent) (f f' : ckFn) (a a' : @List_inst1 ckScalar)
    (r r' : ckScalar) (w w' : UInt32) (c c' : ckCert) :
  Logic.eq p p' -> Logic.eq f f' -> Logic.eq a a' -> Logic.eq r r' -> Logic.eq w w' -> Logic.eq c c' ->
  Lean.eq (ckCheck p i e f a r w c) Bool_true -> Lean.eq (ckCheck p' i e f' a' r' w' c') Bool_true.
Proof. intros Hp Hf Ha Hr Hw Hc K. destruct Hp, Hf, Ha, Hr, Hw, Hc. exact K. Qed.

(** The twins that [checkAt] and [Certificate.target?] need, in the generator's relation form. The [Ident]
    of an entry and of a callee is not twinned ([Clight.Positive] holds no [Nat]). *)
Module Type CheckAtTwins.
  Parameter ScalarB : Type.
  Parameter decScalar : ScalarB -> ckScalar.
  Parameter UInt32B : Type.
  Parameter decUInt32 : UInt32B -> UInt32.
  Parameter CertB : Type.
  Parameter decCert : CertB -> ckCert.
  Parameter InputB : Type.
  Parameter decInput : InputB -> ckInput.
  Parameter RouteB : Type.
  Parameter decRoute : RouteB -> ckRoute.
  Parameter PInputB : Type.
  Parameter decPInput : PInputB -> ckPInput.
  Parameter FnB : Type.
  Parameter decFn : FnB -> ckFn.

  Parameter inputB : CertB -> @Option_inst1 InputB.
  Parameter inputB__R : forall cB : CertB,
    Logic.eq (CheckB_optmap InputB ckInput decInput (inputB cB)) (ckInputQ (decCert cB)).
  Parameter routeB : CertB -> RouteB.
  Parameter routeB__R : forall cB : CertB, Logic.eq (decRoute (routeB cB)) (ckCRoute (decCert cB)).
  Parameter routeCheckAtB : ckIdent -> @List_inst1 ScalarB -> ScalarB -> UInt32B -> InputB -> RouteB -> Bool.
  Parameter routeCheckAtB__R : forall (e : ckIdent) (aB : @List_inst1 ScalarB) (rB : ScalarB) (wB : UInt32B)
      (iB : InputB) (tB : RouteB),
    Logic.eq (routeCheckAtB e aB rB wB iB tB)
      (ckRouteCheckAt e (CheckB_listmap ScalarB ckScalar decScalar aB) (decScalar rB) (decUInt32 wB) (decInput iB)
         (decRoute tB)).
  Parameter progInB : InputB -> PInputB.
  Parameter progInB__R : forall iB : InputB, Logic.eq (decPInput (progInB iB)) (ckProgIn (decInput iB)).
  Parameter identB : InputB -> ckIdent.
  Parameter identB__R : forall iB : InputB, Logic.eq (identB iB) (ckIdentOf (decInput iB)).
  Parameter fnB : InputB -> FnB.
  Parameter fnB__R : forall iB : InputB, Logic.eq (decFn (fnB iB)) (ckFnOf (decInput iB)).
End CheckAtTwins.

Module CheckB (T : CheckAtTwins).
  Import T.

  (** The binary check: [checkAt]'s match over the twins. *)
  Definition checkAtB (e : ckIdent) (aB : @List_inst1 ScalarB) (rB : ScalarB) (wB : UInt32B) (cB : CertB) : Bool :=
    match inputB cB with
    | @Option_some_inst1 _ iB => routeCheckAtB e aB rB wB iB (routeB cB)
    | @Option_none_inst1 _ => Bool_false
    end.

  Theorem checkAtB__R (e : ckIdent) (aB : @List_inst1 ScalarB) (rB : ScalarB) (wB : UInt32B) (cB : CertB) :
    Logic.eq (checkAtB e aB rB wB cB)
      (ckCheckAt e (CheckB_listmap ScalarB ckScalar decScalar aB) (decScalar rB) (decUInt32 wB) (decCert cB)).
  Proof.
    rewrite CheckB_checkAt_unfold, <- inputB__R.
    unfold checkAtB.
    destruct (inputB cB) as [|iB].
    - reflexivity.
    - transitivity (ckRouteCheckAt e (CheckB_listmap ScalarB ckScalar decScalar aB) (decScalar rB) (decUInt32 wB)
        (decInput iB) (ckCRoute (decCert cB))).
      + rewrite <- routeB__R, <- routeCheckAtB__R. reflexivity.
      + reflexivity.
  Qed.

  (** **Soundness of the binary check (every program).** *)
  Theorem checkAtB_sound (e : ckIdent) (aB : @List_inst1 ScalarB) (rB : ScalarB) (wB : UInt32B) (cB : CertB) :
    Logic.eq (checkAtB e aB rB wB cB) Bool_true ->
    Lean.eq (ckCheckAt e (CheckB_listmap ScalarB ckScalar decScalar aB) (decScalar rB) (decUInt32 wB) (decCert cB))
      Bool_true.
  Proof. intro H. exact (lean_eq_of_eq _ _ (Logic.eq_trans (Logic.eq_sym (checkAtB__R e aB rB wB cB)) H)). Qed.

  (** The binary target. *)
  Definition targetB (cB : CertB) : @Option_inst1 (@Prod_inst3 PInputB (@Prod_inst3 ckIdent FnB)) :=
    match inputB cB with
    | @Option_some_inst1 _ iB =>
        @Option_some_inst1 _ (@Prod_mk_inst3 _ _ (progInB iB) (@Prod_mk_inst3 _ _ (identB iB) (fnB iB)))
    | @Option_none_inst1 _ => @Option_none_inst1 _
    end.

  (** The decoder of a target. *)
  Definition decTarget (t : @Prod_inst3 PInputB (@Prod_inst3 ckIdent FnB)) :
      @Prod_inst3 ckPInput (@Prod_inst3 ckIdent ckFn) :=
    match t with
    | @Prod_mk_inst3 _ _ p ifn =>
        match ifn with
        | @Prod_mk_inst3 _ _ i f => @Prod_mk_inst3 _ _ (decPInput p) (@Prod_mk_inst3 _ _ i (decFn f))
        end
    end.

  Theorem targetB__R (cB : CertB) :
    Logic.eq (CheckB_optmap _ _ decTarget (targetB cB)) (ckTargetQ (decCert cB)).
  Proof.
    rewrite CheckB_target_unfold, <- inputB__R.
    unfold targetB.
    destruct (inputB cB) as [|iB].
    - reflexivity.
    - transitivity (@Option_some_inst1 _ (@Prod_mk_inst3 _ _ (ckProgIn (decInput iB))
        (@Prod_mk_inst3 _ _ (ckIdentOf (decInput iB)) (ckFnOf (decInput iB))))).
      + rewrite <- progInB__R, <- identB__R, <- fnB__R. reflexivity.
      + reflexivity.
  Qed.

  Theorem targetB_sound (cB : CertB) (pB : PInputB) (i : ckIdent) (fB : FnB) :
    Logic.eq (targetB cB) (@Option_some_inst1 _ (@Prod_mk_inst3 _ _ pB (@Prod_mk_inst3 _ _ i fB))) ->
    Logic.eq (ckTargetQ (decCert cB))
      (@Option_some_inst1 _ (@Prod_mk_inst3 _ _ (decPInput pB) (@Prod_mk_inst3 _ _ i (decFn fB)))).
  Proof.
    intro H. exact (Logic.eq_trans (Logic.eq_sym (targetB__R cB)) (Logic.f_equal (CheckB_optmap _ _ decTarget) H)).
  Qed.

  (** [check] from the two binary computations, through the imported [BridgeH.check_of_checkAt]. *)
  Theorem checkB_sound (e : ckIdent) (aB : @List_inst1 ScalarB) (rB : ScalarB) (wB : UInt32B) (cB : CertB)
      (pB : PInputB) (i : ckIdent) (fB : FnB) :
    Logic.eq (checkAtB e aB rB wB cB) Bool_true ->
    Logic.eq (targetB cB) (@Option_some_inst1 _ (@Prod_mk_inst3 _ _ pB (@Prod_mk_inst3 _ _ i fB))) ->
    Lean.eq (ckCheck (decPInput pB) i e (decFn fB) (CheckB_listmap ScalarB ckScalar decScalar aB) (decScalar rB)
               (decUInt32 wB) (decCert cB))
      Bool_true.
  Proof.
    intros H1 H2.
    exact (@BridgeH_check_of_checkAt (decPInput pB) i e (decFn fB) (CheckB_listmap ScalarB ckScalar decScalar aB)
             (decScalar rB) (decUInt32 wB) (decCert cB) (checkAtB_sound e aB rB wB cB H1)
             (lean_eq_of_eq _ _ (targetB_sound cB pB i fB H2))).
  Qed.

  (** **The release's [h] from the binary check.** For every entry [E] and certificate [C]: if [C] and the
      entry's arguments, result, word, program input and function are the decoded values of [cB], [aB], [rB],
      [wB], [pB] and [fB], and [checkAtB] and [targetB] compute to [Bool_true] and to [pB], the entry's callee
      and [fB], then [Lean.eq (BridgeGeneralEntry_Entry_check E C) Bool_true]. *)
  Theorem entry_h_of_checkAtB (E : BridgeGeneralEntry_Entry) (C : ckCert) (aB : @List_inst1 ScalarB) (rB : ScalarB)
      (wB : UInt32B) (cB : CertB) (pB : PInputB) (fB : FnB) :
    Logic.eq (decCert cB) C ->
    Logic.eq (CheckB_listmap ScalarB ckScalar decScalar aB) (BridgeGeneralEntry_Entry_arguments E) ->
    Logic.eq (decScalar rB) (BridgeGeneralEntry_Entry_result E) ->
    Logic.eq (decUInt32 wB) (BridgeGeneralEntry_Entry_word E) ->
    Logic.eq (decPInput pB) (BridgeGeneralEntry_Entry_input E) ->
    Logic.eq (decFn fB) (BridgeGeneralEntry_Entry_fn E) ->
    Logic.eq (checkAtB (BridgeGeneralEntry_Entry_entry E) aB rB wB cB) Bool_true ->
    Logic.eq (targetB cB)
      (@Option_some_inst1 _ (@Prod_mk_inst3 _ _ pB (@Prod_mk_inst3 _ _ (BridgeGeneralEntry_Entry_callee E) fB))) ->
    Lean.eq (BridgeGeneralEntry_Entry_check E C) Bool_true.
  Proof.
    intros HC Ha Hr Hw Hp Hf H1 H2.
    unfold BridgeGeneralEntry_Entry_check.
    exact (CheckB_check_congr _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hp Hf Ha Hr Hw HC
             (checkB_sound (BridgeGeneralEntry_Entry_entry E) aB rB wB cB pB (BridgeGeneralEntry_Entry_callee E) fB H1 H2)).
  Qed.
End CheckB.

(** **Non-vacuity of the interface:** the imported types with identity decoders and the imported functions
    as their own twins. *)
Module IdTwins <: CheckAtTwins.
  Definition ScalarB : Type := ckScalar.
  Definition decScalar (x : ScalarB) : ckScalar := x.
  Definition UInt32B : Type := UInt32.
  Definition decUInt32 (x : UInt32B) : UInt32 := x.
  Definition CertB : Type := ckCert.
  Definition decCert (x : CertB) : ckCert := x.
  Definition InputB : Type := ckInput.
  Definition decInput (x : InputB) : ckInput := x.
  Definition RouteB : Type := ckRoute.
  Definition decRoute (x : RouteB) : ckRoute := x.
  Definition PInputB : Type := ckPInput.
  Definition decPInput (x : PInputB) : ckPInput := x.
  Definition FnB : Type := ckFn.
  Definition decFn (x : FnB) : ckFn := x.

  Definition inputB (cB : CertB) : @Option_inst1 InputB := ckInputQ cB.
  Lemma inputB__R (cB : CertB) :
    Logic.eq (CheckB_optmap InputB ckInput decInput (inputB cB)) (ckInputQ (decCert cB)).
  Proof. unfold inputB, decCert; destruct (LeanCodegen_EndToEnd_EntryCheck_Certificate_input__q cB); reflexivity. Qed.
  Definition routeB (cB : CertB) : RouteB := ckCRoute cB.
  Lemma routeB__R (cB : CertB) : Logic.eq (decRoute (routeB cB)) (ckCRoute (decCert cB)).
  Proof. reflexivity. Qed.
  Definition routeCheckAtB (e : ckIdent) (aB : @List_inst1 ScalarB) (rB : ScalarB) (wB : UInt32B) (iB : InputB)
      (tB : RouteB) : Bool :=
    ckRouteCheckAt e aB rB wB iB tB.
  Lemma routeCheckAtB__R (e : ckIdent) (aB : @List_inst1 ScalarB) (rB : ScalarB) (wB : UInt32B) (iB : InputB)
      (tB : RouteB) :
    Logic.eq (routeCheckAtB e aB rB wB iB tB)
      (ckRouteCheckAt e (CheckB_listmap ScalarB ckScalar decScalar aB) (decScalar rB) (decUInt32 wB) (decInput iB)
         (decRoute tB)).
  Proof. exact (Logic.f_equal (fun l => ckRouteCheckAt e l rB wB iB tB) (Logic.eq_sym (CheckB_listmap_id ckScalar aB))). Qed.
  Definition progInB (iB : InputB) : PInputB := ckProgIn iB.
  Lemma progInB__R (iB : InputB) : Logic.eq (decPInput (progInB iB)) (ckProgIn (decInput iB)).
  Proof. reflexivity. Qed.
  Definition identB (iB : InputB) : ckIdent := ckIdentOf iB.
  Lemma identB__R (iB : InputB) : Logic.eq (identB iB) (ckIdentOf (decInput iB)).
  Proof. reflexivity. Qed.
  Definition fnB (iB : InputB) : FnB := ckFnOf iB.
  Lemma fnB__R (iB : InputB) : Logic.eq (decFn (fnB iB)) (ckFnOf (decInput iB)).
  Proof. reflexivity. Qed.
End IdTwins.

Module CheckB_Id := CheckB IdTwins.

(** At the identity instance [checkAtB] is [checkAt] itself. *)
Lemma CheckB_Id_checkAtB_eq (e : ckIdent) (a : @List_inst1 ckScalar) (r : ckScalar) (w : UInt32) (c : ckCert) :
  Logic.eq (CheckB_Id.checkAtB e a r w c) (ckCheckAt e a r w c).
Proof.
  rewrite CheckB_Id.checkAtB__R.
  exact (Logic.f_equal (fun l => ckCheckAt e l r w c) (CheckB_listmap_id ckScalar a)).
Qed.
