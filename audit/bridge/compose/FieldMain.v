(* Copyright (c) 2026 Robert Joseph George. All rights reserved. Authors: Robert Joseph George. SPDX-License-Identifier: LicenseRef-INRIA-NC-CompCert *)

(** * EmitC's field main to a main that reads the field through [lean_ctor_get] and
    [lean_unbox]

    EmitC's field main ([field_fn]: [tmp = g(args); return (uint32_t)(((uint64_t * )tmp)[k] >> 1)])
    reads the first field of the object that [g] returns inline.  The [main] of ccomp's export
    of WrapOfWrap.c ([xmain_fn]: [t1 = g(args); t2 = lean_ctor_get(t1, i); t3 = lean_unbox(t2);
    return (int)t3; return z]) reads it through the two helpers.  This file proves, for every
    program pair [p], [q], that the first run carries to the second when the two helpers are
    internal functions of [q] with lean.h's bodies before SimplLocals:

    - [ctor_get1_runs], [unbox1_runs]: the bodies of [lean_ctor_get] and [lean_unbox] before
      SimplLocals ([ctor_get1_fn], [unbox1_fn], the parameters in memory, the export's
      bodies) run under [function_entry1]: [lean_ctor_get(o, i)] returns the pointer-sized
      word at [m_objs + 8 i] of [o] (with [lean_ctor_obj_cptr] a callee of
      HelperSetters1.v's [objs1]) and [lean_unbox(o)] returns [o >> 1];
    - [field_main_terminates]: under [MainCall.main_call_terminates]'s premises with [p]'s
      [main] at [field_fn] and [q]'s at [xmain_fn], the field offset [8 k] equal to
      [m_objs + 8 i], and the two helpers at their symbols of [q] ([get_callee1],
      [callee1 .. unbox1]), every terminating run of [p] gives a terminating run of [q] with
      the same trace and result (the trace empty when the rows are silent);
    - [field_call_adm_b] and [field_call_adm_b_terminates]: the same premises read off the two
      mains and checked by one boolean (MainCheck's checks, [eqd] at [field_fn] and
      [xmain_fn], and the offset equation by [Ptrofs.eq]).

    Every statement is for every program pair; compose/FrontendTable.v applies them at ccomp's
    export of WrapOfWrap.c. *)

From Stdlib Require Import List ZArith.
From compcert Require Import Coqlib Maps AST Integers Values Memory Globalenvs Events Smallstep.
From compcert Require Import Ctypes Cop Clight Clightdefs.
Require Import Bridge.Internalize Bridge.LeanHeaderConstants Bridge.HelperBodies Bridge.HelperSetters.
Require Import Bridge.HelperSetters1.
Require Bridge.BackendCertificateSemantics Bridge.FrontendEntry.
From Frontend Require Inject Transport.
From Frontend Require Import TransportCheck.
Import TransportCheck.MainCall TransportCheck.MainCheck.

(** * Tactics (HelperSetters1.v's, which its section does not export) *)

Ltac fm_tmp := try unfold set_opttemp; rewrite ?PTree.gso by congruence; apply PTree.gss.

Ltac fm_params F :=
  let L := fresh "L" in
  pose proof F as (_ & _ & L);
  repeat (let P := fresh "P" in apply forall2_cons_inv in L; destruct L as [P L];
          destruct P as (? & ? & ?));
  cbn [fst snd] in *.

Ltac fm_ld := match goal with
  H: forall chunk, access_mode _ = By_value chunk -> Mem.load chunk ?M ?B 0 = Some _
  |- Mem.load _ ?M ?B 0 = Some _ => apply H; first [reflexivity | eassumption] end.

Ltac fm_ev := repeat match goal with
  | |- eval_expr _ _ _ _ (Evar _ _) _ => eapply eval_param; [eassumption | first [reflexivity | eassumption] | fm_ld]
  | |- eval_expr _ _ _ _ (Etempvar _ _) _ => eapply eval_Etempvar; fm_tmp
  | |- eval_expr _ _ _ _ (Econst_int _ _) _ => apply eval_Econst_int
  | |- eval_expr _ _ _ _ (Ecast _ _) _ => eapply eval_Ecast
  | |- eval_expr _ _ _ _ (Ebinop _ _ _ _) _ => eapply eval_Ebinop
  | |- eval_exprlist _ _ _ _ nil _ _ => constructor
  | |- eval_exprlist _ _ _ _ (_ :: _) _ _ => eapply eval_Econs
  | |- _ = Some _ => reflexivity
  end.

Ltac fm_norepet := simpl; repeat constructor; simpl; intuition congruence.

Ltac fm_noL := try (match goal with L : eval_lvalue _ _ _ _ _ _ _ _ |- _ => solve [inversion L] end).

(** * The two mains *)

(** EmitC's field read: [(uint32_t)(((uint64_t * )tmp)[k] >> 1)]. *)
Definition field_read (tmp : ident) (ty : type) (k : int) : expr :=
  Ecast (Ebinop Oshr
           (Ederef (Ebinop Oadd (Ecast (Etempvar tmp ty) (Tpointer (Tlong Unsigned noattr) noattr))
                      (Econst_int k (Tint I32 Signed noattr)) (Tpointer (Tlong Unsigned noattr) noattr))
              (Tlong Unsigned noattr))
           (Econst_int (Int.repr 1) (Tint I32 Signed noattr)) (Tlong Unsigned noattr))
        (Tint I32 Unsigned noattr).

(** EmitC's field main: [MainCall.entry_fn] with the field read in the [return]. *)
Definition field_fn (tmp g : ident) (targs : list type) (tres : type) (cc : calling_convention)
    (al : list expr) (k : int) : function := {|
  fn_return := Tint I32 Signed noattr;
  fn_callconv := cc_default;
  fn_params := nil;
  fn_vars := nil;
  fn_temps := (tmp, tres) :: nil;
  fn_body := Ssequence (Ssequence Sskip (Scall (Some tmp) (Evar g (Tfunction targs tres cc)) al))
                       (Ssequence Sskip (Sreturn (Some (field_read tmp tres k)))) |}.

(** The statements of the export's [main]. *)
Definition xcall1 (t1 g : ident) (targs : list type) (cc : calling_convention) (al : list expr)
    (obj : ident) : statement :=
  Scall (Some t1) (Evar g (Tfunction targs (tobj obj) cc)) al.

Definition xcall2 (t1 t2 get : ident) (i : int) (obj : ident) : statement :=
  Scall (Some t2) (Evar get (Tfunction (tobj obj :: Tint I32 Unsigned noattr :: nil) (tobj obj) cc_default))
    (Etempvar t1 (tobj obj) :: Econst_int i (Tint I32 Signed noattr) :: nil).

Definition xcall3 (t2 t3 unbox obj : ident) : statement :=
  Scall (Some t3) (Evar unbox (Tfunction (tobj obj :: nil) (Tlong Unsigned noattr) cc_default))
    (Etempvar t2 (tobj obj) :: nil).

Definition xret1 (t3 : ident) : statement :=
  Sreturn (Some (Ecast (Etempvar t3 (Tlong Unsigned noattr)) (Tint I32 Signed noattr))).

Definition xret0 (z : int) : statement := Sreturn (Some (Econst_int z (Tint I32 Signed noattr))).

(** The export's [main]: [t1 = g(al); t2 = get(t1, i); t3 = unbox(t2); return (int)t3; return z]. *)
Definition xmain_fn (t1 t2 t3 g : ident) (targs : list type) (cc : calling_convention) (al : list expr)
    (get : ident) (i : int) (unbox obj : ident) (z : int) : function := {|
  fn_return := Tint I32 Signed noattr;
  fn_callconv := cc_default;
  fn_params := nil;
  fn_vars := nil;
  fn_temps := (t3, Tlong Unsigned noattr) :: (t2, tobj obj) :: (t1, tobj obj) :: nil;
  fn_body := Ssequence (Ssequence (Ssequence (Ssequence (xcall1 t1 g targs cc al obj) (xcall2 t1 t2 get i obj))
                                             (xcall3 t2 t3 unbox obj)) (xret1 t3)) (xret0 z) |}.

(** * The two helpers before SimplLocals *)

(** [lean_ctor_get]: [return lean_ctor_obj_cptr(o)[i]]. *)
Definition ctor_get1_fn (o i t1 obj cptr : ident) : function := {|
  fn_return := tobj obj; fn_callconv := cc_default;
  fn_params := (o, tobj obj) :: (i, tuint) :: nil; fn_vars := nil;
  fn_temps := (t1, tptr (tobj obj)) :: nil;
  fn_body := Ssequence
      (Scall (Some t1) (Evar cptr (Tfunction (tobj obj :: nil) (tptr (tobj obj)) cc_default))
        (Evar o (tobj obj) :: nil))
      (Sreturn (Some (Ederef (Ebinop Oadd (Etempvar t1 (tptr (tobj obj))) (Evar i tuint) (tptr (tobj obj)))
        (tobj obj)))) |}.

(** [lean_unbox]: [return (size_t)o >> 1]. *)
Definition unbox1_fn (o obj : ident) : function := {|
  fn_return := tulong; fn_callconv := cc_default;
  fn_params := (o, tobj obj) :: nil; fn_vars := nil; fn_temps := nil;
  fn_body := Sreturn (Some (Ebinop Oshr (Ecast (Evar o (tobj obj)) tulong) (Econst_int (Int.repr 1) tint) tulong)) |}.

(** [lean_unbox]'s outcome on a boxed scalar (a [Vlong]): the word shifted right by one. *)
Definition unbox1 (vargs : list val) (v : val) : Prop :=
  exists y, vargs = Vlong y :: nil /\ v = Vlong (Int64.shru y (Int64.repr (Int.unsigned (Int.repr 1)))).

(** [lean_ctor_get]'s outcome: from every call on [(Vptr b ofs, Vint n)] where the word at
    [ofs + m_objs + 8 n] of [b] is a pointer-sized value [v], the run returns [v] with no
    event and keeps the blocks valid at the call. *)
Definition get_runs1 (ge : genv) (h : function) : Prop :=
  forall b ofs n v k m,
  Mem.loadv Mptr m (Vptr b (Ptrofs.add (Ptrofs.add ofs (Ptrofs.repr lean_ctor_object_m_objs_offset))
                              (Ptrofs.mul (Ptrofs.repr 8) (Ptrofs.repr (Int.unsigned n))))) = Some v ->
  ptr_val v -> is_call_cont k ->
  exists m', star (stepf function_entry1) ge (Callstate (Internal h) (Vptr b ofs :: Vint n :: nil) k m) E0
      (Returnstate v k m') /\
    Mem.unchanged_on (fun b _ => Mem.valid_block m b) m m'.

(** The internal function at [g] has [lean_ctor_get]'s type and runs as [get_runs1]. *)
Definition get_callee1 (ge : genv) (g obj : ident) : Prop :=
  exists b h, Genv.find_symbol ge g = Some b /\ Genv.find_funct_ptr ge b = Some (Internal h) /\
    type_of_function h = Tfunction (tobj obj :: tuint :: nil) (tobj obj) cc_default /\ get_runs1 ge h.

(** A load at a memory carries over two memories that keep the earlier blocks. *)
Lemma loadv_kept : forall chunk m m1 m2 a v,
  Mem.loadv chunk m a = Some v ->
  Mem.unchanged_on (fun b _ => Mem.valid_block m b) m m1 ->
  Mem.unchanged_on (fun b _ => Mem.valid_block m1 b) m1 m2 ->
  Mem.loadv chunk m2 a = Some v.
Proof.
  intros chunk m m1 m2 a v L U1 U2.
  destruct a as [| | | | | b ofs]; simpl in L; try discriminate; simpl.
  match type of L with context [if ?c then _ else _] => destruct c as [Z|Z]; [|discriminate L] end.
  assert (VB : Mem.valid_block m b).
  { eapply Mem.valid_access_valid_block. eapply Mem.valid_access_implies;
      [eapply Mem.load_valid_access; exact L | constructor]. }
  eapply Mem.load_unchanged_on; [exact U2 | intros; eapply Mem.valid_block_unchanged_on; [exact U1 | exact VB] |].
  eapply Mem.load_unchanged_on; [exact U1 | intros; exact VB | exact L].
Qed.

(** THE RUN OF [lean_ctor_get] BEFORE SimplLocals: at every [ge] whose [cptr] is a callee of
    [objs1] (HelperSetters1.v's [lean_ctor_obj_cptr]), [ctor_get1_fn] runs as [get_runs1]. *)
Theorem ctor_get1_runs : forall (ge : genv) o i t1 obj cptr,
  o <> i -> cptr <> o -> cptr <> i ->
  callee1 ge cptr (Tfunction (tobj obj :: nil) (tptr (tobj obj)) cc_default) objs1 ->
  get_runs1 ge (ctor_get1_fn o i t1 obj cptr).
Proof.
  intros ge o i t1 obj cptr D1 D2 D3 CP bb ofs n v k m L PV CC.
  apply (entry1_run ge (ctor_get1_fn o i t1 obj cptr) _ k m _ m).
  - reflexivity.
  - fm_norepet.
  - simpl. constructor; [split; [constructor | eexists; reflexivity] |].
    constructor; [split; [constructor; reflexivity | eexists; reflexivity] | constructor].
  - intros e m1 F U1. pose proof F as (N & NO & _).
    eapply seq_call_return1 with (R := objs1)
      (vr := Vptr bb (Ptrofs.add ofs (Ptrofs.repr lean_ctor_object_m_objs_offset))).
    + exact CP.
    + reflexivity.
    + apply NO. simpl. intuition congruence.
    + fm_params F. fm_ev.
    + exists bb, ofs. split; reflexivity.
    + exact N.
    + exact U1.
    + exact CC.
    + intros mc' U'.
      assert (F' : frame ge m e (fn_params (ctor_get1_fn o i t1 obj cptr)) (Vptr bb ofs :: Vint n :: nil) mc')
        by (eapply frame_call; [exact F | exact U']).
      fm_params F'. split.
      * eapply eval_Elvalue.
        -- apply eval_Ederef. fm_ev.
        -- eapply deref_loc_value; [reflexivity |].
           match goal with |- Mem.loadv _ _ (Vptr _ ?a) = _ =>
             replace a with (Ptrofs.add (Ptrofs.add ofs (Ptrofs.repr lean_ctor_object_m_objs_offset))
               (Ptrofs.mul (Ptrofs.repr 8) (Ptrofs.repr (Int.unsigned n)))) by reflexivity end.
           eapply loadv_kept; [exact L | exact U1 | exact U'].
      * destruct v; simpl in PV; try contradiction; reflexivity.
Qed.

(** THE RUN OF [lean_unbox] BEFORE SimplLocals: [unbox1_fn] runs as [unbox1] at every [ge]. *)
Theorem unbox1_runs : forall (ge : genv) o obj, runs1 ge (unbox1_fn o obj) unbox1.
Proof.
  intros ge o obj vargs v k m (y & -> & ->) CC.
  apply (entry1_run ge (unbox1_fn o obj) _ k m _ m).
  - reflexivity.
  - fm_norepet.
  - simpl. constructor; [split; [apply val_casted_long_ptr; reflexivity | eexists; reflexivity] | constructor].
  - intros e m1 F U1. pose proof F as (N & _ & _).
    exists (fn_body (unbox1_fn o obj)), (create_undef_temps (fn_temps (unbox1_fn o obj))), m1.
    split; [apply star_refl|]. split; [exact N|]. split; [exact U1|].
    intros m4 FL. fm_params F. eapply return1_step; [exact CC | | | exact FL].
    + fm_ev.
    + reflexivity.
Qed.

(** * The field read *)

(** An evaluation of EmitC's field read loads a word [y] at [o + 8 k] of the object [Vptr b o]
    in [tmp] and returns [(uint32_t)(y >> 1)]. *)
Lemma field_read_inv : forall (ge : genv) e le m tmp obj k v,
  eval_expr ge e le m (field_read tmp (tobj obj) k) v ->
  exists b o y, le ! tmp = Some (Vptr b o) /\
    Mem.loadv Mint64 m (Vptr b (Ptrofs.add o (Ptrofs.mul (Ptrofs.repr 8) (Ptrofs.of_ints k)))) = Some (Vlong y) /\
    v = Vint (Int.repr (Int64.unsigned (Int64.shru y (Int64.repr (Int.unsigned (Int.repr 1)))))).
Proof.
  intros ge e le m tmp obj k v H. unfold field_read in H.
  inversion H; subst; fm_noL. clear H.
  match goal with E : eval_expr _ _ _ _ (Ebinop Oshr _ _ _) _ |- _ => inversion E; subst; fm_noL; clear E end.
  match goal with E : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inversion E; subst; fm_noL; clear E end.
  match goal with E : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inversion E; subst; fm_noL; clear E end.
  match goal with E : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inversion E; subst; clear E end.
  match goal with D : deref_loc _ _ _ _ _ _ |- _ => inversion D; subst; clear D end;
    try (match goal with AM : access_mode _ = _ |- _ => cbn in AM; discriminate end).
  match goal with AM : access_mode _ = By_value _ |- _ => cbn in AM; injection AM; intros <-; clear AM end.
  match goal with E : eval_expr _ _ _ _ (Ebinop Oadd _ _ _) _ |- _ => inversion E; subst; fm_noL; clear E end.
  match goal with E : eval_expr _ _ _ _ (Econst_int _ _) _ |- _ => inversion E; subst; fm_noL; clear E end.
  match goal with E : eval_expr _ _ _ _ (Ecast _ _) _ |- _ => inversion E; subst; fm_noL; clear E end.
  match goal with E : eval_expr _ _ _ _ (Etempvar _ _) _ |- _ => inversion E; subst; fm_noL; clear E end.
  match goal with C2 : sem_cast ?v6 _ (Tpointer _ _) _ = Some ?v4 |- _ =>
    assert (v4 = v6) as ->
      by (destruct v6; unfold sem_cast in C2; cbn in C2; destruct Archi.ptr64; cbn in C2; congruence);
    clear C2
  end.
  match goal with SA : sem_binary_operation _ Oadd ?v6 _ _ _ _ = Some (Vptr _ _) |- _ =>
    destruct v6; cbn in SA; try discriminate; try (destruct Archi.ptr64; cbn in SA; discriminate);
    injection SA; intros; subst; clear SA
  end.
  match goal with SB : sem_binary_operation _ Oshr ?w _ _ _ _ = Some _ |- _ =>
    destruct w; cbn in SB; try discriminate;
    repeat (match type of SB with context [if ?c then _ else _] => destruct c end; try discriminate);
    injection SB; intros <-; clear SB
  end.
  match goal with C1 : sem_cast _ _ (Tint I32 Unsigned noattr) _ = Some v |- _ =>
    cbn in C1; injection C1; intros <-; clear C1 end.
  do 3 eexists. split; [eassumption | split; [eassumption | reflexivity]].
Qed.

(** The load of the field read carries through a memory injection to [q]'s pointer, at the
    address [lean_ctor_get] reads when [8 k = m_objs + 8 i]. *)
Lemma field_load_inject : forall j m tm bv ov y tv i k,
  Mem.inject j m tm -> Val.inject j (Vptr bv ov) tv ->
  Mem.loadv Mint64 m (Vptr bv (Ptrofs.add ov (Ptrofs.mul (Ptrofs.repr 8) (Ptrofs.of_ints k)))) = Some (Vlong y) ->
  Ptrofs.mul (Ptrofs.repr 8) (Ptrofs.of_ints k) =
    Ptrofs.add (Ptrofs.repr lean_ctor_object_m_objs_offset) (Ptrofs.mul (Ptrofs.repr 8) (Ptrofs.repr (Int.unsigned i))) ->
  exists b2 o2, tv = Vptr b2 o2 /\
    Mem.loadv Mptr tm (Vptr b2 (Ptrofs.add (Ptrofs.add o2 (Ptrofs.repr lean_ctor_object_m_objs_offset))
                                 (Ptrofs.mul (Ptrofs.repr 8) (Ptrofs.repr (Int.unsigned i))))) = Some (Vlong y).
Proof.
  intros j m tm bv ov y tv i k MI VI LY KO.
  inversion VI; subst.
  match goal with [ JB : j bv = Some (?b2, ?dl) |- _ ] =>
    exists b2, (Ptrofs.add ov (Ptrofs.repr dl)); split; [reflexivity |];
    assert (AI : Val.inject j (Vptr bv (Ptrofs.add ov (Ptrofs.mul (Ptrofs.repr 8) (Ptrofs.of_ints k))))
                   (Vptr b2 (Ptrofs.add (Ptrofs.add ov (Ptrofs.mul (Ptrofs.repr 8) (Ptrofs.of_ints k))) (Ptrofs.repr dl))))
      by (econstructor; [exact JB | reflexivity]);
    destruct (Mem.loadv_inject _ _ _ _ _ _ _ MI LY AI) as (v2 & LY' & YI);
    inversion YI; subst;
    replace (Ptrofs.add (Ptrofs.add (Ptrofs.add ov (Ptrofs.repr dl)) (Ptrofs.repr lean_ctor_object_m_objs_offset))
               (Ptrofs.mul (Ptrofs.repr 8) (Ptrofs.repr (Int.unsigned i))))
      with (Ptrofs.add (Ptrofs.add ov (Ptrofs.mul (Ptrofs.repr 8) (Ptrofs.of_ints k))) (Ptrofs.repr dl));
    [exact LY' |
     rewrite KO, !Ptrofs.add_assoc; f_equal; rewrite (Ptrofs.add_commut (Ptrofs.repr dl)), !Ptrofs.add_assoc;
     reflexivity]
  end.
Qed.

(** THE TAIL OF THE EXPORT'S [main]: from the return of [g] with [Vptr b2 o2], where the word at
    [o2 + m_objs + 8 i] of [b2] is a boxed scalar [Vlong y], with [get] and [unbox] at their
    symbols of [ge] as [get_callee1] and [callee1 .. unbox1], the rest of [xmain_fn] runs to
    [Returnstate (Vint (Int.repr (Int64.unsigned (y >> 1)))) Kstop] with no event.  Every
    [ge]. *)
Lemma xmain_tail : forall t1 t2 t3 get i unbox obj z (ge : genv) fq le0 b2 o2 tm y,
  Mem.loadv Mptr tm (Vptr b2 (Ptrofs.add (Ptrofs.add o2 (Ptrofs.repr lean_ctor_object_m_objs_offset))
                               (Ptrofs.mul (Ptrofs.repr 8) (Ptrofs.repr (Int.unsigned i))))) = Some (Vlong y) ->
  get_callee1 ge get obj ->
  callee1 ge unbox (Tfunction (tobj obj :: nil) (Tlong Unsigned noattr) cc_default) unbox1 ->
  fn_return fq = Tint I32 Signed noattr ->
  exists tm3, star step1 ge
    (Returnstate (Vptr b2 o2) (Kcall (Some t1) fq empty_env le0
       (Kseq (xcall2 t1 t2 get i obj) (Kseq (xcall3 t2 t3 unbox obj) (Kseq (xret1 t3) (Kseq (xret0 z) Kstop))))) tm)
    E0 (Returnstate (Vint (Int.repr (Int64.unsigned (Int64.shru y (Int64.repr (Int.unsigned (Int.repr 1)))))))
          Kstop tm3).
Proof.
  intros until y. intros LD (bg & hg & FSG & FFG & TYG & RG) (bu & hu & FSU & FFU & TYU & RU) FR.
  destruct (RG b2 o2 i (Vlong y)
    (Kcall (Some t2) fq empty_env (set_opttemp (Some t1) (Vptr b2 o2) le0)
       (Kseq (xcall3 t2 t3 unbox obj) (Kseq (xret1 t3) (Kseq (xret0 z) Kstop)))) tm LD I I)
    as (tmg & STG & _).
  destruct (RU (Vlong y :: nil) (Vlong (Int64.shru y (Int64.repr (Int.unsigned (Int.repr 1)))))
    (Kcall (Some t3) fq empty_env (set_opttemp (Some t2) (Vlong y) (set_opttemp (Some t1) (Vptr b2 o2) le0))
       (Kseq (xret1 t3) (Kseq (xret0 z) Kstop))) tmg (ex_intro _ y (conj eq_refl eq_refl)) I)
    as (tmu & STU & _).
  exists tmu.
  change step1 with (stepf function_entry1).
  eapply star_left; [apply step_returnstate | | reflexivity].
  eapply star_left; [apply step_skip_seq | | reflexivity].
  eapply star_trans.
  { eapply call1_star with (vargs := Vptr b2 o2 :: Vint i :: nil);
      [exact FSG | exact FFG | symmetry; exact TYG | reflexivity | apply PTree.gempty | | exact STG].
    econstructor; [eapply eval_Etempvar; unfold set_opttemp; apply PTree.gss | reflexivity |].
    econstructor; [apply eval_Econst_int | reflexivity | constructor]. }
  eapply star_left; [apply step_skip_seq | | reflexivity].
  eapply star_trans.
  { eapply call1_star with (vargs := Vlong y :: nil);
      [exact FSU | exact FFU | symmetry; exact TYU | reflexivity | apply PTree.gempty | | exact STU].
    econstructor; [eapply eval_Etempvar; unfold set_opttemp; apply PTree.gss | reflexivity | constructor]. }
  eapply star_left; [apply step_skip_seq | | reflexivity].
  apply star_one. eapply step_return_1;
    [ eapply eval_Ecast; [eapply eval_Etempvar; unfold set_opttemp; apply PTree.gss | reflexivity]
    | rewrite FR; reflexivity
    | reflexivity ].
  all: traceEq.
Qed.

(** * The field main to the export's main, for every program pair *)

(** The [return] cast of the field read, [uint32_t] to [int], keeps the word (64-bit target). *)
Lemma sem_cast_u2s : forall w m v,
  sem_cast (Vint w) (Tint I32 Unsigned noattr) (Tint I32 Signed noattr) m = Some v -> v = Vint w.
Proof.
  intros w m v H.
  assert (E : sem_cast (Vint w) (Tint I32 Unsigned noattr) (Tint I32 Signed noattr) m = Some (Vint w))
    by (first [ reflexivity
              | unfold sem_cast, classify_cast; assert (P64 : Archi.ptr64 = true) by reflexivity;
                rewrite P64; reflexivity ]).
  rewrite E in H. congruence.
Qed.

Section FIELDMAIN.

Variable eqd : globdef fundef type -> globdef fundef type -> bool.
Hypothesis EQD : forall d d', eqd d d' = true -> d = d'.
Variables p q : program.
Variables (g tp t1 t2 t3 get unbox obj : ident) (targs : list type) (cc : calling_convention)
  (alp alq : list expr) (k i z : int).
Hypothesis SIDE : Inject.side_b (set_main p g) (set_main q g) = true.
Hypothesis COMMON : common_reach_b eqd (set_main p g) (set_main q g) = true.
Variable A : list external_function.
Variable rows : list (external_function * extcall_sem).
Hypothesis ADM : adm_ext_b A (set_main p g) = true.
Hypothesis ROWS : Forall (Transport.row_ok (set_main p g) (set_main q g)) rows.
Hypothesis INC : incl A (map fst rows).
Hypothesis CENV : prog_comp_env q = prog_comp_env p.
Hypothesis TIM : exists tm0, Genv.init_mem q = Some tm0.
Hypothesis PMAIN : (prog_defmap p) ! (prog_main p) = Some (Gfun (Internal (field_fn tp g targs (tobj obj) cc alp k))).
Hypothesis QMAIN : (prog_defmap q) ! (prog_main q) =
  Some (Gfun (Internal (xmain_fn t1 t2 t3 g targs cc alq get i unbox obj z))).
Hypothesis ARGS : forall (ge : genv) e le m vs, eval_exprlist ge e le m alp targs vs ->
  (forall v, In v vs -> forall j, Val.inject j v v) /\
  forall (ge' : genv) e' le' m', eval_exprlist ge' e' le' m' alq targs vs.
Hypothesis KOFF : Ptrofs.mul (Ptrofs.repr 8) (Ptrofs.of_ints k) =
  Ptrofs.add (Ptrofs.repr lean_ctor_object_m_objs_offset) (Ptrofs.mul (Ptrofs.repr 8) (Ptrofs.repr (Int.unsigned i))).
Hypothesis GET : get_callee1 (Clight.globalenv q) get obj.
Hypothesis UNBOX : callee1 (Clight.globalenv q) unbox (Tfunction (tobj obj :: nil) (Tlong Unsigned noattr) cc_default) unbox1.

Let pc := set_main p g.
Let qc := set_main q g.
Let S := Inject.mem_t (Inject.reach g (prog_defs p)).

(** THE FIELD MAIN TO THE EXPORT'S MAIN: [MainCall.main_call_terminates] with [p]'s [main] at
    EmitC's field main and [q]'s at the export's [main] that reads the field through [get] and
    [unbox]. *)
Theorem field_main_terminates : forall t r,
  BackendCertificateSemantics.lean_terminates (semantics1 p) t r ->
  (Forall (fun x => Transport.kind_E0 (snd x)) rows -> t = Events.E0) /\
  BackendCertificateSemantics.lean_terminates (semantics1 q) t r.
Proof.
  intros t r [s0 s1 n I R F].
  change (Clight.initial_state p s0) in I. change (starN step1 (Clight.globalenv p) n s0 t s1) in R.
  change (Clight.final_state s1 r) in F.
  destruct TIM as [tm0 TM].
  pose proof (check_def eqd EQD pc qc SIDE COMMON) as DEF.
  pose proof (check_fun_adm pc qc SIDE A ADM) as FUN.
  pose proof (check_ext_adm pc A ADM) as EXT.
  pose proof (check_var pc qc SIDE) as VAR.
  pose proof (check_main pc qc SIDE) as SG.
  pose proof (Transport.gmatch_j0 (fun ef => In ef A) (fun ef => In ef A) pc qc S DEF FUN EXT) as GM.
  inversion I as [b f m0 ge0 IM FS FF TY]; subst. clear I.
  unfold ge0 in FS, FF.
  destruct (proj1 (Genv.find_def_symbol _ _ _) PMAIN) as (b' & FS' & FD').
  assert (b' = b) as -> by congruence.
  apply Genv.find_funct_ptr_iff in FF.
  assert (f = Internal (field_fn tp g targs (tobj obj) cc alp k)) as -> by congruence.
  (* the main frame of [p] up to the call *)
  fwd. match goal with [ FE : function_entry1 _ _ _ _ _ _ _ |- _ ] => inversion FE; subst; clear FE end.
  cbn [field_fn fn_params fn_vars fn_temps fn_body app] in *.
  match goal with [ A : alloc_variables _ _ _ nil _ _ |- _ ] => inversion A; subst; clear A end.
  match goal with [ B : bind_parameters _ _ _ nil _ _ |- _ ] => inversion B; subst; clear B end.
  fwd. fwd. fwd. fwd.
  match goal with [ C : classify_fun _ = _ |- _ ] => simpl in C; injection C as <- <- <- end.
  match goal with [ V : eval_expr _ _ _ _ (Evar _ _) _ |- _ ] =>
    destruct (evar_fun _ _ _ _ _ _ _ _ V) as (l & FL & ->); clear V end.
  rewrite Genv.find_funct_find_funct_ptr in *.
  match goal with [ AL : eval_exprlist _ _ _ _ alp _ _ |- _ ] => destruct (ARGS _ _ _ _ _ AL) as [NP AQ] end.
  match goal with [ R : starN step1 _ _ (Callstate ?fd ?vs ?K ?m) _ _ |- _ ] =>
    assert (NPL : forall sg', s1 <> Plug.plug K sg')
      by (inversion F; subst; apply returnstate_not_plug; discriminate);
    destruct (Plug.starN_unplug _ K I _ _ _ _ R (Callstate fd vs Kstop m) eq_refl NPL) as
      (n1 & n2 & u1 & u2 & v & m2 & AR & B & -> & ->); clear R NPL
  end.
  (* the call is a run of [q] *)
  match goal with [ FD : Genv.find_funct_ptr _ l = Some ?fd |- _ ] => rename FD into FDl end.
  destruct (Transport.gm_symb _ _ _ _ _ _ GM g l SG FL) as (l' & FL' & J).
  destruct (Transport.gm_funct _ _ _ _ _ _ GM _ _ _ _ J FDl) as (_ & FDl' & OK).
  match type of IM with _ = Some ?mi =>
    assert (MS0 : Transport.match_states (fun ef => In ef A) (fun ef => In ef A) pc qc S (Callstate fd vargs Kstop mi) (Callstate fd vargs Kstop tm0));
    [ apply Transport.ms_call with (j := Transport.j0 pc qc S) (e := empty_env); auto;
      [ exact (Transport.init_inject (fun ef => In ef A) (fun ef => In ef A) pc qc S DEF FUN EXT VAR mi tm0 IM TM)
      | rewrite <- (Genv.init_mem_genv_next _ IM); apply Ple_refl
      | apply inject_list_self; auto
      | constructor
      | exact I ] | ]
  end.
  assert (SIM : forall ef, In ef A \/ In ef A -> Transport.ext_sim (fun ef => In ef A) (fun ef => In ef A) pc qc S ef)
    by (intros efa [Hin | Hin]; eapply Transport.ext_sim_rows; try exact ROWS; try exact CENV; exact (INC efa Hin)).
  destruct (Transport.starN_adm (fun ef => In ef A) (fun ef => In ef A) pc qc S CENV SIM _ _ _ _ AR _ MS0)
    as (_ & T0 & ts & TR & MS1).
  (* the rest of [p]'s main: the field read *)
  clear AR. revert TR.
  fwd. fwd. fwd. fwd. fwd.
  match goal with [ V : eval_expr _ _ _ _ (field_read _ _ _) _ |- _ ] =>
    destruct (field_read_inv _ _ _ _ _ _ _ _ V) as (bv & ov & y & LT & LY & ->); clear V end.
  rewrite PTree.gss in LT. injection LT; intros ->.
  match goal with [ R : starN step1 _ _ _ _ _ |- _ ] =>
    inversion R; subst; [| match goal with [ ST : step1 _ _ _ _ |- _ ] => inversion ST end ]
  end.
  inversion F; subst. intros TR.
  match goal with [ SC : sem_cast _ _ _ _ = Some (Vint r) |- _ ] =>
    apply sem_cast_u2s in SC; injection SC; intros ->; clear SC
  end.
  inversion MS1; subst.
  match goal with [ MC : Transport.match_cont _ _ _ _ Kstop _ |- _ ] => inversion MC; subst end.
  match goal with [ MI : Mem.inject _ _ _, VI : Val.inject _ (Vptr bv ov) _ |- _ ] =>
    destruct (field_load_inject _ _ _ _ _ _ _ i k MI VI LY KOFF) as (b2 & o2 & -> & LOAD) end.
  (* [q]'s run *)
  destruct (proj1 (Genv.find_def_symbol _ _ _) QMAIN) as (bq & FSQ & FDQ).
  set (fq := xmain_fn t1 t2 t3 g targs cc alq get i unbox obj z) in *.
  set (Kq := Kcall (Some t1) fq empty_env (create_undef_temps (fn_temps fq))
               (Kseq (xcall2 t1 t2 get i obj) (Kseq (xcall3 t2 t3 unbox obj)
                 (Kseq (xret1 t3) (Kseq (xret0 z) Kstop))))).
  assert (Q1 : starN step1 (Clight.globalenv q) 6 (Callstate (Internal fq) nil Kstop tm0) Events.E0
                 (Callstate fd vargs Kq tm0)).
  { eapply starN_step; [ eapply step_internal_function; eapply function_entry1_intro with (m1 := tm0);
      [ constructor | constructor | constructor | reflexivity ] | | reflexivity ].
    eapply starN_step; [ apply step_seq | | reflexivity ].
    eapply starN_step; [ apply step_seq | | reflexivity ].
    eapply starN_step; [ apply step_seq | | reflexivity ].
    eapply starN_step; [ apply step_seq | | reflexivity ].
    apply starN_one.
    eapply step_call; [ reflexivity | apply evar_fun_eval; [exact FL' | reflexivity] | apply AQ
                      | rewrite Genv.find_funct_find_funct_ptr; exact FDl' | assumption ]. }
  pose proof (Plug.starN_plug (Clight.globalenv q) Kq I _ _ _ _ TR) as Q2.
  destruct (xmain_tail t1 t2 t3 get i unbox obj z (Clight.globalenv q) fq (create_undef_temps (fn_temps fq))
    b2 o2 _ y LOAD GET UNBOX eq_refl) as (tm3 & ST3).
  destruct (Smallstep.star_starN ST3) as (n3 & Q3).
  pose proof (BackendCertificateSemantics.lean_starN_trans _ _ _ _ _ _ _ _ Q1 _ _ _
             (BackendCertificateSemantics.lean_starN_trans _ _ _ _ _ _ _ _ Q2 _ _ _ Q3)) as QT.
  rewrite E0_left, E0_right in QT. rewrite ?E0_left, ?E0_right.
  split.
  - intros KE. apply T0.
    intros efa [Hin | Hin]; eapply Transport.silent_rows; try exact ROWS; try exact KE; exact (INC efa Hin).
  - eapply (BackendCertificateSemantics.Lean_terminates (semantics1 q) _ _ (Callstate (Internal fq) nil Kstop tm0)
           _ _).
    + eapply Clight.initial_state_intro; [exact TM | exact FSQ | apply Genv.find_funct_ptr_iff; exact FDQ | reflexivity].
    + exact QT.
    + constructor.
Qed.

End FIELDMAIN.

(** * The field main by a boolean check, for every program pair *)

(** The parts of EmitC's field main: the temporary, the callee, its type, the arguments and the
    field index. *)
Definition field_parts (f : function) :
    option (ident * ident * list type * type * calling_convention * list expr * int) :=
  match fn_temps f, fn_body f with
  | (tmp, _) :: _, Ssequence (Ssequence _ (Scall _ (Evar g (Tfunction targs tres cc)) al))
                     (Ssequence _ (Sreturn (Some (Ecast (Ebinop _ (Ederef (Ebinop _ _ (Econst_int k _) _) _) _ _) _)))) =>
      Some (tmp, g, targs, tres, cc, al, k)
  | _, _ => None
  end.

(** The parts of the export's [main]: the three temporaries, the arguments of the first call,
    the index of [get]'s call and the last [return] constant. *)
Definition xmain_parts (f : function) : option (ident * ident * ident * list expr * int * int) :=
  match fn_temps f, fn_body f with
  | (t3, _) :: (t2, _) :: (t1, _) :: _,
    Ssequence (Ssequence (Ssequence (Ssequence (Scall _ _ al) (Scall _ _ (_ :: Econst_int i _ :: nil))) _) _)
      (Sreturn (Some (Econst_int z _))) => Some (t1, t2, t3, al, i, z)
  | _, _ => None
  end.

(** [field_main_terminates]'s premises that are booleans, read off the two mains:
    [MainCheck.main_call_adm_b]'s checks with [eqd] at [field_fn] and [xmain_fn] (at the
    object tag [obj] and the helpers [get] and [unbox]) and the offset equation by
    [Ptrofs.eq]. *)
Definition field_call_adm_b (A : list external_function) (eqd : globdef fundef type -> globdef fundef type -> bool)
    (obj get unbox : ident) (p q : program) : bool :=
  match main_fn p, main_fn q with
  | Some fp, Some fq =>
      match field_parts fp, xmain_parts fq with
      | Some (tp, g, targs, tres, cc, alp, k), Some (t1, t2, t3, alq, i, z) =>
          eqd (Gfun (Internal fp)) (Gfun (Internal (field_fn tp g targs (tobj obj) cc alp k))) &&
          eqd (Gfun (Internal fq)) (Gfun (Internal (xmain_fn t1 t2 t3 g targs cc alq get i unbox obj z))) &&
          Inject.side_b (set_main p g) (set_main q g) &&
          common_reach_b eqd (set_main p g) (set_main q g) &&
          adm_ext_b A (set_main p g) && init_ok_b q && args_b alp alq targs &&
          Ptrofs.eq (Ptrofs.mul (Ptrofs.repr 8) (Ptrofs.of_ints k))
            (Ptrofs.add (Ptrofs.repr lean_ctor_object_m_objs_offset)
               (Ptrofs.mul (Ptrofs.repr 8) (Ptrofs.repr (Int.unsigned i))))
      | _, _ => false
      end
  | _, _ => false
  end.

(** THE FIELD MAIN BY THE CHECK: when [field_call_adm_b] holds, the composite tables are equal,
    a list [rows] meets [Transport.row_ok] from [p] to [q] and lists each external of [A], and
    [get] and [unbox] are internal functions of [q] that run as [lean_ctor_get] and
    [lean_unbox] ([get_callee1], [callee1 .. unbox1]), every terminating run of [p] gives one of
    [q] with the same trace and result ([field_main_terminates]).  Every program pair. *)
Theorem field_call_adm_b_terminates (A : list external_function) rows eqd
  (EQD : forall d d', eqd d d' = true -> d = d') obj get unbox p q :
  field_call_adm_b A eqd obj get unbox p q = true -> prog_comp_env q = prog_comp_env p ->
  Forall (Transport.row_ok p q) rows -> incl A (map fst rows) ->
  get_callee1 (Clight.globalenv q) get obj ->
  callee1 (Clight.globalenv q) unbox (Tfunction (tobj obj :: nil) (Tlong Unsigned noattr) cc_default) unbox1 ->
  forall t r,
  BackendCertificateSemantics.lean_terminates (semantics1 p) t r ->
  (Forall (fun x => Transport.kind_E0 (snd x)) rows -> t = Events.E0) /\
  BackendCertificateSemantics.lean_terminates (semantics1 q) t r.
Proof.
  unfold field_call_adm_b. intros B CENV ROWS INC GET UNBOX t r R.
  destruct (main_fn p) as [fp|] eqn:MP; [|discriminate].
  destruct (main_fn q) as [fq|] eqn:MQ; [|discriminate].
  destruct (field_parts fp) as [[[[[[[tp g] targs] tres] cc] alp] k]|]; [|discriminate].
  destruct (xmain_parts fq) as [[[[[[t1 t2] t3] alq] i] z]|]; [|discriminate].
  apply andb_prop in B as [B KO]. apply andb_prop in B as [B ARGS].
  apply andb_prop in B as [B INIT]. apply andb_prop in B as [B NOEXT].
  apply andb_prop in B as [B COMMON]. apply andb_prop in B as [B SIDE].
  apply andb_prop in B as [FP FQ]. apply EQD in FP. apply EQD in FQ.
  apply Ptrofs.same_if_eq in KO.
  assert (PMAIN : (prog_defmap p) ! (prog_main p) = Some (Gfun (Internal (field_fn tp g targs (tobj obj) cc alp k)))).
  { unfold main_fn in MP. destruct ((prog_defmap p) ! (prog_main p)) as [[[f|]|]|]; try discriminate.
    injection MP; intros ->. rewrite FP. reflexivity. }
  assert (QMAIN : (prog_defmap q) ! (prog_main q) =
    Some (Gfun (Internal (xmain_fn t1 t2 t3 g targs cc alq get i unbox obj z)))).
  { unfold main_fn in MQ. destruct ((prog_defmap q) ! (prog_main q)) as [[[f|]|]|]; try discriminate.
    injection MQ; intros ->. rewrite FQ. reflexivity. }
  exact (field_main_terminates eqd EQD p q g tp t1 t2 t3 get unbox obj targs cc alp alq k i z SIDE COMMON A rows
    NOEXT ROWS INC CENV (init_ok_b_sound q INIT) PMAIN QMAIN (args_b_sound _ _ _ ARGS) KO GET UNBOX t r R).
Qed.

(** * Either main by one check *)

(** WHY [MainCheck.main_call_adm_b] REFUSES THE EXPORT'S FIELD MAIN, AT EVERY TABLE: it reads
    [q]'s [main] with [c0_parts], C0's form ([tmp = g(al); return (int)tmp; return z]: a call
    and a [return] in the first statement, then the [return] of a constant), and [xmain_fn]'s
    first statement is the sequence of its three calls ([g], [get], [unbox]) and [return
    (int)t3], so [c0_parts] is [None] and the check takes its last branch, [false], whatever
    [A], [eqd] and [p].  Every argument of [xmain_fn]; every program pair. *)
Lemma c0_parts_xmain t1 t2 t3 g targs cc al get i unbox obj z :
  c0_parts (xmain_fn t1 t2 t3 g targs cc al get i unbox obj z) = None.
Proof. reflexivity. Qed.

Lemma main_call_adm_b_c0_none (A : list external_function) eqd p q fq :
  main_fn q = Some fq -> c0_parts fq = None -> main_call_adm_b A eqd p q = false.
Proof.
  intros MQ C. unfold main_call_adm_b. rewrite MQ, C.
  destruct (main_fn p) as [fp|]; [destruct (entry_parts fp) as [[[[[[? ?] ?] ?] ?] ?]|] |]; reflexivity.
Qed.

Lemma main_call_adm_b_xmain (A : list external_function) eqd p q t1 t2 t3 g targs cc al get i unbox obj z :
  main_fn q = Some (xmain_fn t1 t2 t3 g targs cc al get i unbox obj z) -> main_call_adm_b A eqd p q = false.
Proof. intros MQ. exact (main_call_adm_b_c0_none A eqd p q _ MQ (c0_parts_xmain _ _ _ _ _ _ _ _ _ _ _ _)). Qed.

(** [main_any_adm_b]: [MainCheck.main_call_adm_b] (C0's main: [return (int)g(al); return z]) or
    [field_call_adm_b] (the export's field main through the helpers [get] and [unbox] at the
    object tag [obj]), at the same table [A]: FrontendEntry.v's either-main check
    [main_any_b] at the field check (FrontendEntry.v states it at every second check). *)
Definition main_any_adm_b (A : list external_function) (eqd : globdef fundef type -> globdef fundef type -> bool)
    (obj get unbox : ident) (p q : program) : bool :=
  Bridge.FrontendEntry.main_any_b (field_call_adm_b A eqd obj get unbox) A eqd p q.

(** THE FIELD CHECK IS SOUND WHERE THE HELPERS RUN AS LEAN.H'S: when [get] and [unbox] are
    internal functions of [q] that run as [lean_ctor_get] and [lean_unbox], [field_call_adm_b]
    is sound at [q] ([FrontendEntry.main_sound_at], from [field_call_adm_b_terminates]): the
    premise that [FrontendEntry.main_export_terminates], [main_export_behaves],
    [main_compiled_adm] and FrontendTable.v's [main_compiled_ext] take at the field check.
    Every program [q], table [A] and list [rows]. *)
Lemma field_main_sound (A : list external_function) rows eqd (EQD : forall d d', eqd d d' = true -> d = d')
  obj get unbox q :
  get_callee1 (Clight.globalenv q) get obj ->
  callee1 (Clight.globalenv q) unbox (Tfunction (tobj obj :: nil) (Tlong Unsigned noattr) cc_default) unbox1 ->
  Bridge.FrontendEntry.main_sound_at (field_call_adm_b A eqd obj get unbox) A rows q.
Proof.
  intros GET UNBOX p F CENV ROWS INC.
  exact (field_call_adm_b_terminates A rows eqd EQD obj get unbox p q F CENV ROWS INC GET UNBOX).
Qed.

(** EITHER MAIN BY THE CHECK: when [main_any_adm_b] holds, the composite tables are equal, a
    list [rows] meets [Transport.row_ok] from [p] to [q] and lists each external of [A], and,
    when the field form is the one that holds, [get] and [unbox] are internal functions of [q]
    that run as [lean_ctor_get] and [lean_unbox], every terminating run of [p] gives one of [q]
    with the same trace and result ([FrontendEntry.main_any_b_terminates] at the field check,
    with [field_call_adm_b_terminates]).  Every program pair and table. *)
Corollary main_any_adm_b_terminates (A : list external_function) rows eqd
  (EQD : forall d d', eqd d d' = true -> d = d') obj get unbox p q :
  main_any_adm_b A eqd obj get unbox p q = true -> prog_comp_env q = prog_comp_env p ->
  Forall (Transport.row_ok p q) rows -> incl A (map fst rows) ->
  (field_call_adm_b A eqd obj get unbox p q = true ->
   get_callee1 (Clight.globalenv q) get obj /\
   callee1 (Clight.globalenv q) unbox (Tfunction (tobj obj :: nil) (Tlong Unsigned noattr) cc_default) unbox1) ->
  forall t r,
  BackendCertificateSemantics.lean_terminates (semantics1 p) t r ->
  (Forall (fun x => Transport.kind_E0 (snd x)) rows -> t = Events.E0) /\
  BackendCertificateSemantics.lean_terminates (semantics1 q) t r.
Proof.
  intros B CENV ROWS INC HELP.
  exact (Bridge.FrontendEntry.main_any_b_terminates (field_call_adm_b A eqd obj get unbox) A rows eqd EQD p q B
    CENV ROWS INC (fun F => field_call_adm_b_terminates A rows eqd EQD obj get unbox p q F CENV ROWS INC
      (proj1 (HELP F)) (proj2 (HELP F)))).
Qed.
